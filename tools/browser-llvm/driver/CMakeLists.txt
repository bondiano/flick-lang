# CMake build for the single-entry WebAssembly-only LLVM+LLD WASI driver (#2536).
# Built either as an external project inside LLVM/LLD or against an installed
# cross-compiled WebAssembly-only LLVM+LLD build tree.
cmake_minimum_required(VERSION 3.20)
project(flick-llvm-wasm-driver LANGUAGES CXX)

set(CMAKE_CXX_STANDARD 17)
set(CMAKE_CXX_STANDARD_REQUIRED ON)

option(FLICK_DRIVER_SLIM "Omit LLVM New Pass Manager default<O2> pipeline (size ablation)" OFF)
set(LLVM_BUILD_DIR "" CACHE PATH "Path to cross-compiled WebAssembly-only LLVM+LLD build directory")
set(LLVM_SOURCE_DIR "" CACHE PATH "Path to LLVM source directory (llvm/)")
set(LLD_SOURCE_DIR "" CACHE PATH "Path to LLD source directory (lld/)")

if(NOT LLVM_BUILD_DIR)
  message(FATAL_ERROR "LLVM_BUILD_DIR must point to the cross-compiled LLVM+LLD build directory")
endif()

find_package(LLVM REQUIRED CONFIG PATHS "${LLVM_BUILD_DIR}/lib/cmake/llvm" NO_DEFAULT_PATH)
find_package(LLD REQUIRED CONFIG PATHS "${LLVM_BUILD_DIR}/lib/cmake/lld" NO_DEFAULT_PATH)

message(STATUS "Found cross LLVM ${LLVM_PACKAGE_VERSION} in ${LLVM_DIR}")
message(STATUS "Found cross LLD in ${LLD_DIR}")

add_executable(llvm-wasm-driver llvm_wasm_driver.cpp)
set_target_properties(llvm-wasm-driver PROPERTIES SUFFIX ".wasm")

target_include_directories(llvm-wasm-driver PRIVATE
  ${LLVM_INCLUDE_DIRS}
  ${LLD_INCLUDE_DIRS}
  "${LLVM_BUILD_DIR}/include"
  "${LLVM_BUILD_DIR}/tools/lld/include"
)
if(LLVM_SOURCE_DIR)
  target_include_directories(llvm-wasm-driver PRIVATE "${LLVM_SOURCE_DIR}/include")
endif()
if(LLD_SOURCE_DIR)
  target_include_directories(llvm-wasm-driver PRIVATE "${LLD_SOURCE_DIR}/include")
endif()

target_compile_definitions(llvm-wasm-driver PRIVATE
  ${LLVM_DEFINITIONS}
  LLVM_VERSION_STRING="${LLVM_PACKAGE_VERSION}"
)

if(FLICK_DRIVER_SLIM)
  target_compile_definitions(llvm-wasm-driver PRIVATE FLICK_DRIVER_SLIM=1)
  llvm_map_components_to_libnames(DRIVER_LLVM_LIBS
    Core
    IRReader
    AsmParser
    BitReader
    Support
    Target
    TargetParser
    MC
    AsmPrinter
    CodeGen
    SelectionDAG
    WebAssemblyCodeGen
    WebAssemblyAsmParser
    WebAssemblyDesc
    WebAssemblyInfo
  )
else()
  llvm_map_components_to_libnames(DRIVER_LLVM_LIBS
    Core
    IRReader
    AsmParser
    BitReader
    Passes
    Support
    Target
    TargetParser
    MC
    AsmPrinter
    CodeGen
    SelectionDAG
    WebAssemblyCodeGen
    WebAssemblyAsmParser
    WebAssemblyDesc
    WebAssemblyInfo
  )
endif()

target_link_libraries(llvm-wasm-driver PRIVATE
  lldWasm
  lldCommon
  ${DRIVER_LLVM_LIBS}
)

add_executable(wasm-ld wasm_ld_main.cpp)
set_target_properties(wasm-ld PROPERTIES SUFFIX ".wasm")
target_include_directories(wasm-ld PRIVATE
  ${LLVM_INCLUDE_DIRS}
  ${LLD_INCLUDE_DIRS}
  "${LLVM_BUILD_DIR}/include"
  "${LLVM_BUILD_DIR}/tools/lld/include"
)
if(LLVM_SOURCE_DIR)
  target_include_directories(wasm-ld PRIVATE "${LLVM_SOURCE_DIR}/include")
endif()
if(LLD_SOURCE_DIR)
  target_include_directories(wasm-ld PRIVATE "${LLD_SOURCE_DIR}/include")
endif()
target_compile_definitions(wasm-ld PRIVATE ${LLVM_DEFINITIONS})
target_link_libraries(wasm-ld PRIVATE lldWasm lldCommon)
