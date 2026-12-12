$ErrorActionPreference = 'Stop'
$revision = '23fd0341e823a332ce5df21a1897c8afcbf34471'
$root = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..')).Path
$checker = Join-Path $root '.lake/lean4lean'
$oldLeanPath = $env:LEAN_PATH
Push-Location $root
try {
    if (-not (Test-Path -LiteralPath $checker)) {
        git clone --no-checkout https://github.com/digama0/lean4lean.git $checker
        if ($LASTEXITCODE -ne 0) { throw 'Could not clone lean4lean' }
        git -C $checker checkout --detach $revision
        if ($LASTEXITCODE -ne 0) { throw 'Could not check out the pinned lean4lean revision' }
    }
    $head = git -C $checker rev-parse HEAD
    if ($LASTEXITCODE -ne 0 -or $head -ne $revision) {
        throw "lean4lean must be checked out at $revision"
    }
    $checkerChanges = git -C $checker status --porcelain --untracked-files=no
    if ($LASTEXITCODE -ne 0 -or $checkerChanges) { throw 'lean4lean has tracked changes' }
    if ((Get-Content -LiteralPath lean-toolchain -Raw).Trim() -ne
        (Get-Content -LiteralPath (Join-Path $checker 'lean-toolchain') -Raw).Trim()) {
        throw 'VLF and lean4lean use different Lean toolchains'
    }
    $sources = @('VLFProof.lean','lean-toolchain','lakefile.toml','lake-manifest.json',
        'Verify.lean','verification/KernelReplayDriver.lean')
    $sources += @(Get-ChildItem -LiteralPath VLFProof -Filter '*.lean' -Recurse -File |
        Select-Object -ExpandProperty FullName)
    $before = Get-FileHash -LiteralPath $sources
    lake --wfail build
    if ($LASTEXITCODE -ne 0) { throw 'The official Lean build failed' }
    lake env lean -DwarningAsError=true Verify.lean
    if ($LASTEXITCODE -ne 0) { throw 'The axiom audit failed' }
    $oleanFiles = @(Get-ChildItem -LiteralPath '.lake/build/lib/lean' -Filter 'VLFProof.olean*' -File)
    $oleanFiles += @(Get-ChildItem -LiteralPath '.lake/build/lib/lean/VLFProof' -Filter '*.olean*' -Recurse -File)
    $objectPaths = $oleanFiles | Select-Object -ExpandProperty FullName
    $objectsBefore = Get-FileHash -LiteralPath $objectPaths
    Write-Output "Root object SHA-256 $((Get-FileHash -LiteralPath '.lake/build/lib/lean/VLFProof.olean').Hash)"
    Push-Location $checker
    try {
        lake build Lean4Lean.Replay
        if ($LASTEXITCODE -ne 0) { throw 'The lean4lean build failed' }
    } finally { Pop-Location }
    $lakeLeanPath = lake env powershell -NoProfile -Command '$env:LEAN_PATH'
    if ($LASTEXITCODE -ne 0) { throw 'Could not obtain the VLF Lean search path' }
    $env:LEAN_PATH = "$lakeLeanPath;$(Join-Path $checker '.lake/build/lib/lean')"
    lean -DwarningAsError=true --run verification/KernelReplayDriver.lean .lake/build/lib/lean VLFProof
    if ($LASTEXITCODE -ne 0) { throw 'The independent kernel replay failed' }
    if (Compare-Object $before (Get-FileHash -LiteralPath $sources) -Property Hash,Path) {
        throw 'VLF proof sources changed during verification'
    }
    if (Compare-Object $objectsBefore (Get-FileHash -LiteralPath $objectPaths) -Property Hash,Path) {
        throw 'Compiled declarations changed during independent kernel replay'
    }
    Write-Output 'Verified source and object hashes before and after independent replay.'
} finally {
    $env:LEAN_PATH = $oldLeanPath
    Pop-Location
}
