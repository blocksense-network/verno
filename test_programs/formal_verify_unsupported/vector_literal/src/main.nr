fn main(x: u32) {
    let v: [u32] = @[x, x];
    assert(v.len() == 2);
}
