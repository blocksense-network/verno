fn main(n: u32) {
    let mut total: u64 = 0;
    for i in 0..=n {
        total = total + (i as u64);
    }
    assert(total >= 0);
}
