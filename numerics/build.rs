use std::{fs, path::Path};
fn hash(path: &Path, h: &mut u64) {
    if path.is_dir() {
        let mut p: Vec<_> = fs::read_dir(path)
            .unwrap()
            .map(|e| e.unwrap().path())
            .collect();
        p.sort();
        for p in p {
            hash(&p, h);
        }
    } else {
        println!("cargo:rerun-if-changed={}", path.display());
        for b in path
            .to_string_lossy()
            .bytes()
            .chain(fs::read(path).unwrap())
        {
            *h = (*h ^ b as u64).wrapping_mul(1099511628211);
        }
    }
}
fn main() {
    let mut h = 14695981039346656037;
    for p in ["src", "Cargo.toml", "Cargo.lock", "build.rs"] {
        hash(Path::new(p), &mut h);
    }
    println!("cargo:rustc-env=EML_FINGERPRINT=fnv1a64-{h:016x}");
}
