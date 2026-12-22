import Critical.JointCellPartition
import Critical.JointOffKernels

/-! A logarithmic locality radius at the product of the two small
parameters delivers the required height-squared replacement error. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 670000
open Critical.Shield.Method.PointCut

variable {γ H ρ R K A : ℝ} {j : ℕ}

theorem active_local (hγ : 0 < γ) (hh : 0 ≤ H) (ha : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ρ R z₀ : ℝ} {n j : ℕ}, 0 < n → 0 < ρ → 0 < R → ρ ≤ R →
      1/(n:ℝ) ≤ ρ → 0 < z₀ → z₀ ≤ 1 → ∀ {F : Tape j → Test}, Local F ρ H γ →
      ∀ ψ : Test, (∀ x y, ‖ψ (x,y)‖ ≤ (A/R^2)*coarsePolynomialWeight R x) →
      ∀ u : Cubes n, ∀ a b : Tape j,
        (∀ l, ∀ z ∈ testing (OffBall.reading K (ρ/R*z₀) ρ) (unitCoarseGridCentre n u),
          (a l z).re = (b l z).re) →
        |cell ρ R F ψ u a - cell ρ R F ψ u b| ≤ z₀^2*(ρ/R)^5/2 := by
  obtain ⟨B,hB,h⟩ := exists_abs_physicalKernelSourceCellPairing_sub_le_of_near_exp hγ
  obtain ⟨K,hK,hl⟩ := log_cost (by positivity : 0 < γ/(128*Real.pi))
    (by positivity : 0 ≤ A*3^6*B*H)
  refine ⟨K,(by positivity : 0 < 32*Real.pi).trans_le hK,?_⟩
  intro ρ R z₀ n j hn hρ hr hle h₂ hz hu F hf ψ hψ u a b hab
  letI : Fact (0 < 1/ρ) := ⟨by positivity⟩
  have hq : 0 < ρ/R := div_pos hρ hr
  have hw := weight_pos R u
  obtain ⟨h₁,h₃⟩ := hl (mul_pos hq hz)
    ((mul_le_of_le_one_right hq.le hu).trans ((div_le_one hr).mpr hle)) hρ
  have h₄ : (ρ/R*z₀)^5/2 ≤ z₀^2*(ρ/R)^5/2 := by
    rw [mul_pow,mul_comm]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hz.le hu (by decide)) (by positivity)) (by norm_num)
  have hs := grid_volume hn h₂ u
  have hd := h hρ h₁ (unitCoarseGridCentre n u) (unitCoarseGridSource n u)
    (measurableSet_unitCoarseGridSource n u) hs.1 hs.2 (F a) (F b) hh
    (hf.decay a) (hf.decay b) (hf.near _ h₁ _ a b hab) ψ
    (by positivity : 0 ≤ (A*3^6/R^2)*cellWeight R u)
    (weight_inside hn hr h₂ hle hψ ha u)
  have hp := mul_pos (sq_pos_of_pos hq) hw
  unfold cell
  rw [← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact hd.trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right (h₃.trans h₄) hp.le))

variable {γ H S A L B β C : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {s : Seed.Setup β} (m : Method s)

theorem active (hl : 0 ≤ L) (hb : 0 < B) (hγ : 0 < γ) (hh : 0 ≤ H) (ha : 0 ≤ A)
    (hs : 0 ≤ S) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {N ρ R z₀ : ℝ} (i : Cutoff) (r : Seed.Mesh s N (micro L B i))
      {j : ℕ}, j < r.k → 1 ≤ i.length → 0 < ρ → ρ ≤ 1 → ρ ≤ R → r.t j ≤ ρ^2 → 0 < z₀ → z₀ ≤ 1 →
      ∀ (F : Tape j → Test), Measurable (joint F) → Local F ρ H γ →
      Moments (supply P) (m.data W φ i r j) F ρ i.length S k →
      ∀ ψ : Test, (∀ x y, ‖ψ (x,y)‖ ≤ (A/R^2)*coarsePolynomialWeight R x) →
      Nonempty (PointCut.CellsAt (supply P) i.length (ρ/R) z₀ C k 0
        (Source.observed (supply P) (m.data W φ i r j) F ψ)) := by
  obtain ⟨D,hD,hm⟩ := weight_mass
  obtain ⟨K,hK,hlocal⟩ := active_local hγ hh ha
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
  intro N ρ R z₀ i r j hj hi hρ hu hle ht hz hz' F hf hloc hm' ψ hψ
  have hr := hρ.trans_le hle
  have hq : 0 < ρ/R := div_pos hρ hr
  obtain ⟨n,hn,h₁,h₂⟩ := grid_number hρ hu
  have hd : 0 ≤ m.padding φ i r j :=
    (mul_nonneg i.positive.le φ.radius_nonneg).trans (le_max_left _ _)
  obtain ⟨b,hb₁,hb₂⟩ := palette (q := ρ/R*z₀) hn hρ h₁ hK hU hd
    (margin_bound m i r hl hb hj hρ ht)
  let Y := m.data W φ i r j
  have hy : Measurable Y := m.data_measurable W φ i r j
  have hwt := (hm hn hρ hr hle h₁ h₂).trans
    (by unfold C; linarith only [h₀,hcost] : D ≤ C)
  have hc' : M ≤ C := by unfold C; linarith only [hD,hcost]
  have hc'' : E₀*A*S ≤ C := by unfold C; linarith only [hD,h₀]
  have hcount := hb₂.trans (mul_le_mul_of_nonneg_right hc' (by positivity))
  rw [Real.log_mul hq.ne' hz.ne',abs_of_nonpos (add_nonpos
    (Real.log_nonpos hq.le ((div_le_one hr).mpr hle)) (Real.log_nonpos hz.le hz'))] at hcount
  have hlog : 1 + -(Real.log (ρ/R)+Real.log z₀) = logMass (ρ/R) z₀ := by
    rw [logMass,abs_of_nonpos (Real.log_nonpos hq.le ((div_le_one hr).mpr hle)),
      abs_of_nonpos (Real.log_nonpos hz.le hz')]
    ring
  rw [hlog] at hcount
  have hp := hmom hn hρ hr hle h₂ ha hs hi hy hf hm' ψ hψ
  have hp' (u : Cubes n) (p : ℕ) :
      (∫ z, |cell ρ R F ψ u (Y z)|^p ∂(supply P)) ≤ scalar C i.length k p ^ p := by
    have hlog := Real.log_nonneg hi
    have hpos : 0 ≤ scalar (E₀*A*S) i.length k p := by unfold scalar; positivity
    exact (hp u p).2.trans (pow_le_pow_left₀ hpos (scalar_mono hi hc'' k p) p)
  exact active_grid W φ m i r hj hn (by unfold OffBall.reading; positivity : 0 < OffBall.reading K (ρ/R*z₀) ρ)
    hb₁ hq hc hcount (cellWeight R) (weight_small R) hwt (cell ρ R F ψ)
    (measurable_cell hf _ _ _) (fun u p => (hp u p).1) hp'
    (hlocal hn hρ hr hle h₂ hz hz' hloc ψ hψ) _
    (decompose hn hρ hr hy hf ψ (fun u => (hp u 1).1))

end Critical.Shield.Alarm.OffBall.Source
