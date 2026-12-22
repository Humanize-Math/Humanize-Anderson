import PaperAlignment.PrefixThermalSpeed
import PaperAlignment.PrefixBothGains

/-! Retain the quadratic transient under an arbitrary choice of smoothing fraction. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan.Track
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance thinGains1Fact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1500000
variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {n i j : ℕ} {a b c d x y u e K H z₁ γ : ℝ}
local notation "μ₀" => (law P : Measure (Space Ω))
local notation "N" => v.p.i.length

variable {r : Track v}


open Force Force.Mean Force.Mean.PairPath
variable {A R U T : ℝ}

def SeedEven_σ (r : Track v) : Prop :=
  let t := r.logRadius 0
  let F := curve_σ μ₀ (r.field 0 t) coarseCovarianceOrder t
  ∀ z, F (-z) = F z

def EvenGain_σ (C : ℝ) : Prop :=
  ∀ {x y : ℝ}, x ≤ y → ∀ {F : ℝ → PairPath.Data 2}, Exact_σ F x →
    (∀ z, F x (-z) = F x z) →
    PairPath.observe_σ (n := 2) y (F y) ≤ C * Real.exp (-(y-x))^2 * PairPath.rawCost (n := 2) x (F x)

theorem both_gains_σ : ∃ C : ℝ, 0 ≤ C ∧ DecayRate_σ 2 C ∧ EvenGain_σ C := by
  obtain ⟨C,hC,h⟩ := decay_rate_σ (n:=2) (Or.inl rfl)
  obtain ⟨D,hD,hd⟩ := quadratic_gain_σ
  refine ⟨C+D,by positivity,?_,?_⟩
  · intro x y hxy F he
    exact (h hxy he).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) (by positivity))
      (raw_nonneg (n:=2) _ _))
  · intro x y hxy F he heven
    have hu := hd hxy he.1 heven he.2.1 (G:=F y) (fun e => congrArg F e) he.2.2
    exact hu.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (by positivity))
      (raw_nonneg (n:=2) _ _))

theorem Speed_σ.even_bound {C E : ℝ} (h : r.Speed_σ coarseCovarianceOrder u H) (he : r.Steps_σ coarseCovarianceOrder E)
    (ho : v.p.Origin W φ L B) (hmv : MovingProbes m)
    (hC : 0 ≤ C) (hc : DecayRate_σ 2 C) (hq : EvenGain_σ C) (heven : r.SeedEven_σ) (hH : 0 ≤ H) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (hy : x ≤ u) :
    PairPath.observe_σ (n := 2) x (curve_σ μ₀ (r.field j x) coarseCovarianceOrder x) ≤
      C * (Real.exp (-(x-r.logRadius 0))^2 *
        fullCost_σ μ₀ (r.field 0 (r.logRadius 0)) (r.logRadius 0) coarseCovarianceOrder + (j:ℝ)*E + H) := by
  have h₀ : r.logRadius 0 ∈ Icc (r.logRadius 0) (r.logRadius (0+1)) :=
    ⟨le_rfl,r.ordered 0 (Nat.zero_le _)⟩
  have g := r.mean_regular_σ ho hmv (Nat.zero_le _) h₀
  have hi := hq ((r.mean_start_le hj).trans hx.1)
    (curve_exact_σ coarseCovarianceOrder g.field (input_limited g.input 2)) heven
  have hs := h.sum he ho hmv hC hc hj hx le_rfl hy
  rw [sub_self,neg_zero,Real.exp_zero] at hs
  refine hs.trans ((add_le_add (add_le_add hi le_rfl)
    (mul_le_mul_of_nonneg_left (sub_le_self 1 (Real.exp_pos _).le) (mul_nonneg hC hH))).trans_eq ?_)
  unfold fullCost_σ
  ring


end Critical.Shield.Alarm.OffBall.Source.Scan.Track
