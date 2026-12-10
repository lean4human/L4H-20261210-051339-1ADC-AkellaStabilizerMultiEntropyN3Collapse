-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Quantum.Entanglement.StabilizerMultiEntropyCollapse

private theorem akellaPauliSet_eq :
    AkellaCollapse.pauliSet =
      D5.S3.Quantum.Information.BinaryStabilizerLocalInequivalence.pauliSet := by
  ext A
  change (∃ c ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ),
      A = c • (1 : AkellaCollapse.QubitMatrix) ∨
        A = c • AkellaCollapse.qubitX ∨
        A = c • AkellaCollapse.qubitY ∨
        A = c • AkellaCollapse.qubitZ) ↔
    (∃ c ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ),
      ∃ g : D5.S3.Quantum.Information.StabilizerPairLocalUnitaryInequivalence.Pauli,
        A = c • D5.S3.Quantum.Information.StabilizerPairLocalUnitaryInequivalence.pauliMatrix g)
  constructor
  · rintro ⟨c, hc, h | h | h | h⟩
    · exact ⟨c, hc, .I, h⟩
    · exact ⟨c, hc, .X, h⟩
    · exact ⟨c, hc, .Y, h⟩
    · exact ⟨c, hc, .Z, h⟩
  · rintro ⟨c, hc, g, h⟩
    cases g with
    | I => exact ⟨c, hc, Or.inl h⟩
    | X => exact ⟨c, hc, Or.inr (Or.inl h)⟩
    | Y => exact ⟨c, hc, Or.inr (Or.inr (Or.inl h))⟩
    | Z => exact ⟨c, hc, Or.inr (Or.inr (Or.inr h))⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro N party ψ hψ hn
  have hψ' :
      D5.S3.Quantum.Information.BinaryStabilizerLocalInequivalence.StabilizedBy
        D5.S3.Quantum.Information.BinaryStabilizerLocalInequivalence.pauliSet ψ := by
    rw [← akellaPauliSet_eq]
    exact hψ
  exact D5.S3.Quantum.Entanglement.StabilizerMultiEntropyCollapse.result N party ψ hψ' hn
