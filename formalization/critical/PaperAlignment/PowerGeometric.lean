import PaperAlignment.PowerDyadic

/-! Integer moment estimate in terms of the graph norm of the kinetic operator. -/
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}
open Alarm Readout Pulse Screen.CutHeat Reset Method.MeanPath Seed
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {L A N M ξ T τ w : ℝ} {q : Plan β} {m : Method q.setup}
  {r d η K ρ : ℝ} {a : Course (Space Ω) m}
  {z : Space Ω} {l : ℕ} {u : UV}
  {o : Optic (Space Ω) β} {hG : matrixCube G (1/8)}
namespace Powers

def ratio (p : ℕ) := (1/16:ℝ)^(p:ℝ)⁻¹
def growth (p : ℕ) := 1 + (1-ratio p)⁻¹

theorem ratio_nonneg (p : ℕ) : 0 ≤ ratio p := by unfold ratio; positivity

theorem ratio_lt {p : ℕ} (hp : 0 < p) : ratio p < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)

theorem root_pow {p : ℕ} (hp : 0 < p) {s : ℝ} (hs : 0 ≤ s) :
    (s^(p:ℝ)⁻¹)^p = s := by
  rw [←Real.rpow_mul_natCast hs,inv_mul_cancel₀ (by positivity : (p:ℝ) ≠ 0), Real.rpow_one]

theorem growth_nn {p : ℕ} (hp : 0 < p) : 0 ≤ growth p :=
  add_nonneg zero_le_one (inv_nonneg.mpr (sub_nonneg.mpr (ratio_lt hp).le))

theorem dyadic_bound {p : ℕ} (hp : 0 < p) {L : ℝ} (hl : 0 ≤ L)
    (F : ℕ → Field) (h₀ : massP p (F 0) ≤ L^p * (Real.exp t^2)^2)
    (hstep : ∀ i, massP p (diff F i) ≤ L^p * (stage t i)^2) (n : ℕ) :
    massP p (F n) ≤ (growth p * L)^p * Real.exp t^4 := by
  let R := ratio p
  let U := L*(Real.exp t^4)^(p:ℝ)⁻¹
  have hR : 0 ≤ R := ratio_nonneg p
  have hS : 0 < 1-R := sub_pos.mpr (ratio_lt hp)
  have hU : 0 ≤ U := by unfold U; positivity
  have hu : U^p = L^p * Real.exp t^4 := by
    unfold U; rw [mul_pow,root_pow hp (by positivity)]
  have he (k : ℕ) : surf p (F k) + (1-R)⁻¹*U*R^k ≤ growth p*U := by
    induction k with
    | zero =>
      have hh : surf p (F 0) ≤ U := by
        apply le_of_pow_le_pow_left₀ hp.ne' hU
        rw [surf_pow hp.ne',hu]
        exact h₀.trans_eq (by ring)
      rw [pow_zero,mul_one,growth,add_mul,one_mul]
      exact add_le_add hh le_rfl
    | succ k ih =>
      have hc : surf p (diff F k) ≤ U * R^k := by
        apply le_of_pow_le_pow_left₀ hp.ne' (by positivity)
        rw [surf_pow hp.ne',mul_pow,hu,pow_right_comm,
          show R^p = 1/16 from root_pow hp (by norm_num)]
        refine (hstep k).trans_eq ?_
        rw [stage,two_mul,Real.exp_add,div_pow,one_div,inv_pow,←pow_mul,
          Nat.mul_comm k 2,pow_mul,show (4:ℝ)^2=16 by norm_num]
        ring
      have hh := surf_add hp (F k) (diff F k)
      rw [show F k + diff F k = F (k+1) by unfold diff; abel] at hh
      have hsum : U * R^k + (1-R)⁻¹ * U * R^(k+1) = (1-R)⁻¹ * U * R^k := by
        rw [pow_succ]
        field_simp
        ring
      exact (add_le_add (hh.trans (add_le_add le_rfl hc)) le_rfl).trans
        (by rw [add_assoc,hsum];exact ih)
  have ha := (le_add_of_nonneg_right
    (by positivity : 0 ≤ (1-R)⁻¹*U*R^n)).trans (he n)
  rw [←surf_pow hp.ne']
  exact (pow_le_pow_left₀ (surf_nn _ _) ha p).trans_eq (by rw [mul_pow,hu,mul_pow,mul_assoc])

theorem kinetic_power (o : Optic Z β) (v : UnitTorusDomain) (hG : matrixCube G (1/8))
    (p : ℕ) (hs : Small (2*Real.exp t)) (hu : ‖v.val‖ ≤ Real.exp t^2*D)
    (hv : ‖(matrixHeat G hG).D v‖ ≤ D) :
    Integrable (fun x => ‖v.val x‖^(p+2)) ν ∧
      (∫ x, ‖v.val x‖^(p+2) ∂ν) ≤ (growth (p+2) * (factorP o * D))^(p+2) * Real.exp t^4 := by
  have hd := (norm_nonneg _).trans hv
  have hl := mul_nonneg (factorP_nn o) hd
  have hp : 0 < p+2 := by omega
  have hg := growth_nn hp
  refine mass_limit (p+2) (U:=fun i => reads hG v t (0+i))
    (lights16 hG v t 0) (by positivity) ?_
  exact fun n => dyadic_bound hp hl (reads hG v t) (mass_start o v hG p hs hd hu)
    (fun i => mass_difference o v hG p (hs.shrink (width_pos _ _) (width_le _ _)) hv)
    (0+n)

end Powers
end Critical.Shield.Spatial.Quartic
