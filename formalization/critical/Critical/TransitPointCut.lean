import Critical.TransitPointHeat

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPointCutInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {Y : Type} [MeasurableSpace Y] {δ : ℝ}
  (a b : Contact Y δ) (z : Y)


variable {τ σ ε t M n : ℝ} {hτ : 0 < τ}
    {Φ K : UnitTorusOperator}

theorem warm_cut {hσ : 0 < σ} (h : Screen.CutHeat σ hσ Φ ε)
    (ht : 0 < t) (hM : 0 ≤ M) (hs : τ ≤ σ) (hk : ‖K‖ ≤ 1) :
    Warms hτ (M/t) (ε*(M/t)) (Screen.correction M t Φ K) := by
  intro f F hf
  let H := torusFourierHeat (L := 1) σ hσ.le
  let u := ((M/t:ℝ):ℂ) • K (Φ f)
  have hc : ‖u‖ ≤ M/t * F := by
    rw [show ‖u‖ = _ from norm_smul ((M/t:ℝ):ℂ) (K (Φ f)),Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hM ht.le)]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hM ht.le)
    exact ((K.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hk)).trans
      (((Φ.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) h.contract)).trans hf)
  have ha : H.adjoint = H := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact (torusFourierHeat_inner_symmetric hσ.le x y).symm
  have he : ‖Φ.adjoint - H‖ ≤ ε := by
    rw [← ha,norm_sub_rev,← map_sub,ContinuousLinearMap.adjoint.norm_map]
    exact h.tail_bound
  obtain ⟨v,hv,hv'⟩ := heat_prefilter hτ hσ hs u
  have h₀ : H u = torusFourierHeat τ hτ.le v :=
    sub_eq_zero.mp (norm_le_zero_iff.mp hv')
  refine ⟨v,hv.trans hc,?_⟩
  rw [← h₀,show Screen.correction M t Φ K f = Φ.adjoint u by
    unfold u; rw [map_smul]; rfl,← ContinuousLinearMap.sub_apply, mul_assoc]
  exact ((Φ.adjoint - H).le_opNorm _).trans (mul_le_mul he hc (norm_nonneg _) h.nonneg)

def leak (n : ℝ) := 4*Real.exp (-(n^2)/3200)

theorem warm_χ (ht : 0 < t) (hn : 0 < n) (hM : 0 ≤ M) (hs : τ ≤ t/n^2)
    (hk : ‖K‖ ≤ 1) :
    Warms hτ (M/t) (leak n*(M/t)) (Screen.correction M t
      (Screen.CutHeat.operator (div_pos ht (sq_pos_of_pos hn))
        (Seed.χ_measurable t) (Seed.χ_range t)) K) := by
  have he : leak n = 4*Real.exp (-((Real.sqrt t/20)^2)/(8*(t/n^2))) := by
    unfold leak
    rw [div_pow, Real.sq_sqrt ht.le]
    congr 2
    field_simp
    ring
  rw [he]
  exact warm_cut (Screen.CutHeat.of_radius (div_pos ht (sq_pos_of_pos hn))
    (by positivity : 0 < Real.sqrt t/20) (Seed.χ_measurable t) (Seed.χ_range t)
      (Seed.χ_inner ht)) ht hM hs hk

variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}

def priceAt (s : Gauge W φ m B A) (j : ℕ) := q.setup.M/s.grid.t (j+1)

theorem warm_update (h : s.Room w) (j : ℕ) (z : ℕ → Ω)
    (hs : τ ≤ s.grid.t (j+1)/(⌊A⌋₊:ℝ)^2) :
    Warms hτ (priceAt s j) (leak ⌊A⌋₊ * priceAt s j)
      (s.update j (h.mask j z)) := by
  have hk : ‖Screen.multiplication (h.mask j z)‖ ≤ 1 :=
    (Screen.multiplication_mask _ fun x => ψ_range _).norm_le
  have hm : 0 ≤ q.setup.M := q.setup.nonneg
  exact warm_χ (s.grid.pos _) s.rolling_good.2.1.1 hm hs hk

end Gauge.Shot
end Critical.Shield.Method.Vary
