#Requires -Version 7.4
# Run the manuscript checks against an existing successful build.
$ErrorActionPreference = 'Stop'
$root = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..')).Path
Push-Location $root
try {
    if (-not (Test-Path -LiteralPath '.lake/build/lib/lean/VLFProof.olean')) {throw 'Run lake build first'}
    $tasks = [ordered]@{
        'Inspect.lean' = 'statements.txt'
        'verification/ResultAudit.lean' = 'result-audit.log'
        'review/AlignmentChecks.lean' = 'alignment.log'
    }
    foreach ($file in $tasks.Keys) {
        $log = Join-Path '.lake' $tasks[$file]
        lake env lean -DwarningAsError=true $file > $log
        if ($LASTEXITCODE -ne 0) {Get-Content -LiteralPath $log -First 30; throw "Failed $file"}
        Write-Output "$file passed"
    }
    python verification/negative_controls.py > .lake/negative-controls.log
    if ($LASTEXITCODE -ne 0) {throw 'Negative controls failed'}
    Get-Content -LiteralPath '.lake/negative-controls.log'
    foreach ($name in @($tasks.Values) + @('negative-controls.log')) {
        $saved = Join-Path $PSScriptRoot $name
        if (Test-Path -LiteralPath $saved) {
            $newText = (Get-Content -LiteralPath (Join-Path '.lake' $name) -Raw).Replace("`r`n","`n")
            $oldText = (Get-Content -LiteralPath $saved -Raw).Replace("`r`n","`n")
            if ($newText -cne $oldText) {throw "Fresh output differs from $saved"}
            Write-Output "Fresh output matches $name"
        }
    }
} finally {Pop-Location}
