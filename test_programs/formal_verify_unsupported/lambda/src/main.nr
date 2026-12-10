fn main(x: u32) {
    let halve = |y: u32| y / 2;
    assert(halve(x) <= x);
}
