import Critical.AlarmFluxGrid

/-! From polynomially weighted two-point bounds on a marked
source to independent cells on the actual mesh. The fourth-power
normalization is obtained by rescaling the second-power identity. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400

variable {T Z : Type} [MeasurableSpace T] [MeasurableSpace Z]

def Moments (μ : Measure Z) (Y : Z → T) (K : T → Test) (ρ L C S : ℝ) : Prop :=
  ∀ x y, ∀ p : ℕ, 0 < p → Integrable (fun z => |envelopeAt K Y ρ x y z|^p) μ ∧
    (∫ z, |envelopeAt K Y ρ x y z|^p ∂μ) ≤ (C*amount L S p) ^ p

theorem normalized : ∃ D : ℝ, 0 ≤ D ∧
    ∀ {T Z : Type} [MeasurableSpace T] [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ],
    ∀ {ρ R L A C S : ℝ} {n : ℕ}, 0 < n → 0 < ρ → 0 < R → ρ ≤ R → 1/(n:ℝ) ≤ ρ →
    0 ≤ A → 0 ≤ C → 0 ≤ S → 1 ≤ L →
    ∀ {Y : Z → T}, Measurable Y → ∀ {K : T → Test}, Measurable (joint K) →
    Moments μ Y K ρ L C S → ∀ ψ : Test, (∀ x y, ‖ψ (x,y)‖ ≤ (A/R^2)*coarsePolynomialWeight R x) →
    ∀ u : Cubes n, ∀ p : ℕ, Integrable (fun z => |cell ρ R K ψ u (Y z)|^p) μ ∧
      (∫ z, |cell ρ R K ψ u (Y z)|^p ∂μ) ≤ (D*A*C*amount L S p) ^ p := by
  obtain ⟨D,hD,h⟩ := exists_integral_physicalKernelSourceCellPairing_normalized_pow_le
  refine ⟨D*3^6,by positivity,?_⟩
  intro T Z _ _ μ _ ρ R L A C S n hn hρ hr hle h₂ ha hc hs hl Y hy K hK hm ψ hψ u p
  letI : Fact (0 < 1/ρ) := ⟨by positivity⟩
  by_cases hp : p = 0
  · subst p
    simp
  have hb := mul_nonneg hc (bound hl hs p)
  have hK' : Measurable (joint (K ∘ Y)) :=
    hK.comp (measurable_fst.prodMk (hy.comp measurable_snd))
  have hp' := Nat.pos_of_ne_zero hp
  have hh := h μ hρ hr (by positivity : 0 ≤ A*3^6) (weight_pos R u) _ hK' ψ
    _ (measurableSet_unitCoarseGridSource n u) (grid_volume hn h₂ u).2
    (weight_inside hn hr h₂ hle hψ ha u) hb hp' (fun x y => hm x y p hp')
  exact ⟨hh.1,hh.2.trans_eq (by congr 1; ring)⟩


variable {γ H S A L B β C : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {s : Seed.Setup β} (m : Method s)


theorem colored (hl : 0 ≤ L) (hb : 0 < B) (hγ : 0 < γ) (hh : 0 ≤ H) (ha : 0 ≤ A)
    (hs : 0 ≤ S) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {N ρ R σ : ℝ} (i : Cutoff) (r : Seed.Mesh s N (micro L B i))
      {j : ℕ}, j < r.k → 1 ≤ i.length → 0 < ρ → ρ ≤ 1 → ρ ≤ R → r.t j ≤ ρ^2 → Scale i.length (ρ/R) σ →
      ∀ (F : Tape j → Test), Measurable (joint F) → Local F ρ H γ →
      Moments (supply P) (m.data W φ i r j) F ρ i.length S σ →
      ∀ ψ : Test, (∀ x y, ‖ψ (x,y)‖ ≤ (A/R^2)*coarsePolynomialWeight R x) →
      Nonempty (Increment.Marked (supply P)
        (fun z => (ρ/R)^2*observed (supply P) (m.data W φ i r j) F ψ z)
        i.length (ρ/R) C 8) := by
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
  intro N ρ R σ i r j hj hi hρ hu hle ht hσ F hf hloc hm' ψ hψ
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
  have hp := hmom hn hρ hr hle h₂ ha hs hσ.1.le hi hy hf hm' ψ hψ
  let f := cell ρ R F ψ (n := n)
  obtain ⟨c,G,hG,hmG,he,hloc',hmG'⟩ :=
    local_cells W φ m i r hj hn (by unfold reading; positivity : 0 < reading K (ρ/R) ρ)
      hb₁ f (measurable_cell hf _ _ _) (fun u p => (hp u p).1)
      (hlocal hn hρ hr hle h₂ hloc ψ hψ)
  refine assemble hq ((div_le_one hr).mpr hle) hc hi hσ c hcount
    (cellWeight R) (weight_pos R) (weight_small R) hwt
    (fun u z => f u (Y z)) G hG hmG he hloc' ?_ _
    (decompose hn hρ hr hy hf ψ (fun u => (hp u 1).1))
  intro u p
  have he' := bound hi hσ.1.le p
  exact ⟨(hmG' u p).1,(hmG' u p).2.trans ((hp u p).2.trans
    (pow_le_pow_left₀ (mul_nonneg hcost he') (mul_le_mul_of_nonneg_right hc'' he') p))⟩

end Critical.Shield.Alarm.OffBall.Source.Mark

