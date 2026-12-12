# Run after lake build. Use PowerShell 7.4+ for byte-preserving native stdout.
#Requires -Version 7.4
$ErrorActionPreference = 'Stop'
$root = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..')).Path
$oldAbort = $env:LEAN_ABORT_ON_PANIC
Push-Location $root
try {
    $env:LEAN_ABORT_ON_PANIC = '1'
    $out = '.lake/fresh-vlf-proof.ndjson'
    $bin = Join-Path (lean --print-prefix) 'bin'
    if (-not (Test-Path -LiteralPath '.lake/build/lib/lean/VLFProof.olean')) { throw 'Run lake build first' }
    $objects = @(Get-ChildItem -LiteralPath '.lake/build/lib/lean' -Filter 'VLFProof.olean*' -File)
    $objects += @(Get-ChildItem -LiteralPath '.lake/build/lib/lean/VLFProof' -Filter '*.olean*' -Recurse -File)
    $files = @($objects.FullName) + @('VLFProof.lean','verification/Export.lean','verification/check_export.py',
        'lakefile.toml','lean-toolchain','lake-manifest.json')
    $files += @(Get-ChildItem -LiteralPath 'VLFProof' -Recurse -Filter '*.lean' -File | Select-Object -ExpandProperty FullName)
    $before = Get-FileHash -LiteralPath $files
    lean --version
    "Root object SHA-256 $((Get-FileHash -LiteralPath '.lake/build/lib/lean/VLFProof.olean').Hash)"
    lean -DwarningAsError=true -c .lake/Export.c verification/Export.lean
    if ($LASTEXITCODE -ne 0) { throw 'Export driver compilation failed' }
    & (Join-Path $bin 'leanc.exe') -O2 -o .lake/Export.exe .lake/Export.c -lLeanExport
    if ($LASTEXITCODE -ne 0) { throw 'Export driver linking failed' }
    lake env .lake/Export.exe > $out
    if ($LASTEXITCODE -ne 0) { throw 'The declaration export failed' }
    $digest = (Get-FileHash -LiteralPath $out).Hash
    "Export bytes $((Get-Item -LiteralPath $out).Length)"
    "NDJSON SHA-256 $digest"
    python verification/check_export.py
    if ($LASTEXITCODE -ne 0) { throw 'The exported declaration inventory did not match' }
    $config = @{
        export_file_path = (Resolve-Path -LiteralPath $out).Path
        use_stdin = $false
        permitted_axioms = @('propext', 'Classical.choice', 'Quot.sound')
        unpermitted_axiom_hard_error = $true
        nat_extension = $true
        string_extension = $true
        num_threads = 4
        print_success_message = $true
        pp_to_stdout = $true
    }
    $config | ConvertTo-Json -Depth 4 | Set-Content -LiteralPath '.lake/fresh-nanoda.json' -Encoding utf8
    foreach ($checker in @('nanoda_bin','con-leche','con-ron')) {
        $exe = Join-Path $bin "$checker.exe"
        "$checker binary SHA-256 $((Get-FileHash -LiteralPath $exe).Hash)"
        if ($checker -eq 'nanoda_bin') {
            & $exe '.lake/fresh-nanoda.json'
        } else {
            "$checker --verified --jobs=3 --progress=10000"
            & $exe '--verified' '--jobs=3' '--progress=10000' $out
        }
        $status = $LASTEXITCODE
        "$checker exit code $status"
        if ($status -ne 0) { throw "$checker failed" }
        if ($digest -ne (Get-FileHash -LiteralPath $out).Hash) { throw 'Export changed during replay' }
    }
    if (Compare-Object $before (Get-FileHash -LiteralPath $files) -Property Hash,Path) {
        throw 'Project sources or compiled objects changed during verification'
    }
    "Verified unchanged sources, objects and NDJSON SHA-256 $digest"
} finally {
    $env:LEAN_ABORT_ON_PANIC = $oldAbort
    Pop-Location
}
