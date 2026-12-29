//! The comparison protocol has no external inputs.
fn main() {
    if std::env::args_os().len() != 1 {
        eprintln!("This executable takes no arguments.");
        std::process::exit(2);
    }
    flag_resolution_controls::emit();
}
