import Critical.JointOffLocality

/-! Conditional replacement and concentration for the actual tested
source integral on an arbitrary layer of the physical tape. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 760000

variable {γ H S A L B β C : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {s : Seed.Setup β} (m : Method s)

theorem scalar_mono (hl : 1 ≤ L) (hs : S ≤ C) (k p : ℕ) :
    scalar S L k p ≤ scalar C L k p := by
  have hh := Real.log_nonneg hl
  have hl' : 0 < L := zero_lt_one.trans_le hl
  unfold scalar
  gcongr

theorem colored (hl : 0 ≤ L) (hb : 0 < B) (hγ : 0 < γ) (hh : 0 ≤ H) (ha : 0 ≤ A)
    (hs : 0 ≤ S) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {N ρ R : ℝ} (i : Cutoff) (r : Seed.Mesh s N (micro L B i))
      {j : ℕ}, j < r.k → 1 ≤ i.length → 0 < ρ → ρ ≤ 1 → ρ ≤ R → r.t j ≤ ρ^2 →
      ∀ (F : Tape j → Test), Measurable (joint F) → Local F ρ H γ →
      Moments (supply P) (m.data W φ i r j) F ρ i.length S k →
      ∀ ψ : Test, (∀ x y, ‖ψ (x,y)‖ ≤ (A/R^2)*coarsePolynomialWeight R x) →
      Nonempty (Colored (supply P) i.length (ρ/R) C k
        (observed (supply P) (m.data W φ i r j) F ψ)) := by
  obtain ⟨D,hD,hm⟩ := weight_mass
  obtain ⟨K,hK,hlocal⟩ := local_normalized hγ hh ha
  have hsep := m.separation_pos φ L B
  let U := 2*m.separation φ L B
  have hU : 0 ≤ U := by unfold U; positivity
  let M := (8*(2*K+U)+3)^4
  obtain ⟨E₀,hE₀,hmom⟩ := normalized
  let C := 1 + D + M + E₀*A*S
  have h₀ : 0 ≤ M := by unfold M; positivity
  have hcost : 0 ≤ E₀*A*S := by positivity
  have hc : 1 ≤ C := by unfold C; linarith only [hD,h₀,
    hcost]
  refine ⟨C,hc,?_⟩
  intro N ρ R i r j hj hi hρ hu hle ht F hf hloc hm' ψ hψ
  have hr := hρ.trans_le hle
  have hq : 0 < ρ/R := div_pos hρ hr
  obtain ⟨n,hn,h₁,h₂⟩ := grid_number hρ hu
  have hd : 0 ≤ m.padding φ i r j :=
    (mul_nonneg i.positive.le φ.radius_nonneg).trans (le_max_left _ _)
  obtain ⟨b,hb₁,hb₂⟩ := palette (q := ρ/R) hn hρ h₁ hK hU hd
    (margin_bound m i r hl hb hj hρ ht)
  let Y := m.data W φ i r j
  have hy : Measurable Y := m.data_measurable W φ i r j
  have hwt := (hm hn hρ hr hle h₁ h₂).trans
    (by unfold C; linarith only [h₀,hcost] : D ≤ C)
  have hc' : M ≤ C := by unfold C; linarith only [hD,hcost]
  have hc'' : E₀*A*S ≤ C := by unfold C; linarith only [hD,h₀]
  have hcount := hb₂.trans (mul_le_mul_of_nonneg_right hc' (by positivity))
  have hp := hmom hn hρ hr hle h₂ ha hs hi hy hf hm' ψ hψ
  have hp' (u : Cubes n) (p : ℕ) :
      (∫ z, |cell ρ R F ψ u (Y z)|^p ∂(supply P)) ≤ scalar C i.length k p ^ p := by
    have hlog := Real.log_nonneg hi
    have hpos : 0 ≤ scalar (E₀*A*S) i.length k p := by unfold scalar; positivity
    exact (hp u p).2.trans (pow_le_pow_left₀ hpos (scalar_mono hi hc'' k p) p)
  exact grid_colored W φ m i r hj hn (by unfold reading; positivity : 0 < reading K (ρ/R) ρ)
    hb₁ hq hc hcount (cellWeight R) (weight_small R) hwt (cell ρ R F ψ)
    (measurable_cell hf _ _ _) (fun u p => (hp u p).1) hp'
    (hlocal hn hρ hr hle h₂ hloc ψ hψ) _
    (decompose hn hρ hr hy hf ψ (fun u => (hp u 1).1))

end Critical.Shield.Alarm.OffBall.Source


