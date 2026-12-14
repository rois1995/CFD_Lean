import Lake
open Lake DSL

package fp2_native

lean_lib Fp2Native

target fpenv.o pkg : System.FilePath := do
  let src ← inputFile (pkg.dir / "fpenv.c") true
  buildLeanO (pkg.buildDir / "fpenv.o") src #[] #["-ffp-contract=off", "-fno-fast-math"]

extern_lib libfp2env pkg := do
  let obj ← fpenv.o.fetch
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "fp2env") #[obj]
