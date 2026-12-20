# Peixoto 2017, in Lean

A Lean 4 formalization, in progress, of Peixoto (2017), "Nonparametric Bayesian inference of the microcanonical stochastic block model", <https://doi.org/10.1103/PhysRevE.95.012317>.

This paper belongs to the hub [lean4-netsci-community-detection](https://github.com/formal-network-science/lean4-netsci-community-detection) (Community detection), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

This page is rewritten when the formalization is done.

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## License

Apache-2.0: [LICENSE](LICENSE).
