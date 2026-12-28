use feedback_loss_controls::{census, cost, report, shifted};

fn main() {
    let [s, m] = census();
    for (i, (a, b)) in s.into_iter().zip(m).enumerate() {
        println!("loss {i} {a} {b}");
    }
    for mode in 0..=1 {
        for t in 0..=144 {
            let (loss, excess) = report(&shifted(mode == 1, t));
            println!("mix {mode} {t} {loss} {excess}");
        }
    }
    for i in [
        80, 90, 100, 110, 120, 130, 134, 140, 150, 160, 170, 180, 190, 200,
    ] {
        let value = (cost(i as f64 / 100.) * 1e7).round() as i64;
        println!("step {i} {value}");
    }
    let (t, d) = feedback_loss_controls::endpoint();
    println!(
        "ceiling {} {}",
        (t * 1e6).round() as i64,
        (d * 1e6).round() as i64
    );
}
