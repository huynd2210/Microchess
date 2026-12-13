@echo off
setlocal EnableExtensions
title Microchess Exact-Outcome Web App
cd /d "%~dp0"

set "PORT=8080"
if not "%~1"=="" set "PORT=%~1"
set "URL=http://127.0.0.1:%PORT%"

:: If the server is already running on this port, just open the browser
powershell -NoProfile -WindowStyle Hidden -Command "try { $r = Invoke-WebRequest -UseBasicParsing -Uri '%URL%/healthz' -TimeoutSec 1; if ($r.StatusCode -eq 200) { exit 0 } } catch {}; exit 1" >nul 2>&1
if %errorlevel%==0 (
    echo [INFO] Microchess Web App is already running at %URL%. Opening browser...
    start "" "%URL%"
    exit /b 0
)

:: Find Python 3
set "PY_CMD="
where python >nul 2>&1
if not errorlevel 1 (
    set "PY_CMD=python"
) else (
    where py >nul 2>&1
    if not errorlevel 1 (
        set "PY_CMD=py -3"
    )
)
if not defined PY_CMD (
    echo [ERROR] Python 3 was not found in PATH.
    echo Please install Python 3 and try again.
    pause
    exit /b 1
)

:: Ensure C++ oracle binary exists (build if missing)
if not exist "web\oracle.exe" (
    echo [INFO] web\oracle.exe not found. Attempting to compile with g++...
    where g++ >nul 2>&1
    if errorlevel 1 (
        echo [ERROR] Missing web\oracle.exe and g++ is not in PATH.
        pause
        exit /b 1
    )
    g++ -O3 -std=c++20 -o "web\oracle.exe" "web\oracle.cpp"
    if errorlevel 1 (
        echo [ERROR] Failed to compile web\oracle.cpp.
        pause
        exit /b 1
    )
)

:: Check required tablebase files
if not exist "tb\microchess_tb6.bin" (
    echo [ERROR] Missing tb\microchess_tb6.bin
    pause
    exit /b 1
)
if not exist "tb\microchess_dtd6.bin" (
    echo [ERROR] Missing tb\microchess_dtd6.bin
    pause
    exit /b 1
)

echo ============================================================
echo   4x5 Microchess Exact-Outcome Proof Web App
echo   URL: %URL%
echo   Close this window or press Ctrl+C to stop the server.
echo ============================================================
echo.

:: Wait for server /healthz in background, then open default browser
start "" /b powershell -NoProfile -WindowStyle Hidden -Command "for ($i = 0; $i -lt 40; $i++) { try { $r = Invoke-WebRequest -UseBasicParsing -Uri '%URL%/healthz' -TimeoutSec 1; if ($r.StatusCode -eq 200) { Start-Process '%URL%'; exit 0 } } catch {} Start-Sleep -Milliseconds 250 }"

:: Start server in foreground
%PY_CMD% "web\server.py" --host 127.0.0.1 --port %PORT%
set "EXIT_CODE=%errorlevel%"

if not "%EXIT_CODE%"=="0" (
    echo.
    echo [ERROR] Server exited with code %EXIT_CODE%.
    pause
)
exit /b %EXIT_CODE%
