import Critical.SpatialCorrect

/-! The descending heat times are fixed independently of the noise.
The final time is between the microscopic time and four times it. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}

def stage (t : ℝ) (i : ℕ) := Real.exp (2*t) / 4^i

def width (t : ℝ) (i : ℕ) := Real.sqrt (2*stage t i)

theorem stage_pos (t : ℝ) (i : ℕ) : 0 < stage t i := by unfold stage; positivity

theorem width_pos (t : ℝ) (i : ℕ) : 0 < width t i :=
  Real.sqrt_pos.mpr (mul_pos (by norm_num) (stage_pos t i))

theorem width_sq (t : ℝ) (i : ℕ) : width t i ^ 2 = 2*stage t i :=
  Real.sq_sqrt (mul_pos (by norm_num) (stage_pos t i)).le

theorem stage_top (t : ℝ) : stage t 0 = Real.exp t ^ 2 := by
  rw [stage,two_mul,Real.exp_add,pow_zero,div_one,sq]

theorem stage_eq (t : ℝ) (i : ℕ) : stage t i = 4*quarterTime t i := by
  rw [stage,quarterTime,pow_succ]
  ring

theorem stage_le (t : ℝ) (i : ℕ) : stage t i ≤ Real.exp t ^ 2 := by
  rw [← stage_top,stage,stage,pow_zero,div_one]
  exact div_le_self (Real.exp_pos _).le (one_le_pow₀ (by norm_num))

theorem stage_mono (t : ℝ) : Antitone (stage t) :=
  antitone_nat_of_succ_le fun i => by
    change quarterTime t i ≤ _
    rw [stage_eq]
    linarith only [quarter_pos t i]

theorem width_le (t : ℝ) (i : ℕ) : width t i ≤ 2*Real.exp t := by
  apply (sq_le_sq₀ (width_pos _ _).le (by positivity)).mp
  rw [width_sq,mul_pow]
  linarith only [stage_le t i,sq_nonneg (Real.exp t)]

theorem spread (t : ℝ) (i : ℕ) :
    stepRadius t i ≤ width t i ∧ width t i ^ 2 ≤ 3*stepRadius t i ^ 2 ∧
    width t i ≤ 2*stepRadius t i := by
  have hh := step_pos t i
  have hw := width_pos t i
  rw [← sq_le_sq₀ hh.le hw.le,← sq_le_sq₀ hw.le (by positivity : 0 ≤ 2*stepRadius t i),
    width_sq,step_sq,stage_eq,mul_pow,step_sq]
  constructor
  · linarith only [quarter_pos t i]
  constructor <;> linarith only [quarter_pos t i]

theorem step_top (t : ℝ) (i : ℕ) : stepRadius t i ^ 2 ≤ Real.exp t ^ 2 := by
  have hh := stage_le t i
  rw [stage_eq] at hh
  rw [step_sq]
  linarith only [hh,quarter_pos t i]

theorem final_index (h : Real.exp (-3*M) ≤ τ) (hs : τ ≤ Real.exp t ^ 2)
    (ht : Real.exp t ≤ 1) :
    ∃ k : ℕ, (k:ℝ) ≤ 3*M ∧ (∀ i ≤ k, τ ≤ stage t i) ∧ width t k ≤ 8*Real.sqrt τ := by
  have hτ := (Real.exp_pos _).trans_le h
  have he (k : ℕ) (hk : τ ≤ stage t k) : (k:ℝ) ≤ 3*M := by
    have hu : Real.exp (k:ℝ) ≤ (4:ℝ)^k := by
      rw [← mul_one (k:ℝ),Real.exp_nat_mul]
      have hb : Real.exp (1/2) ≤ 2 := by
        have hx := Real.add_one_le_exp (-(1/2))
        rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at hx
        linarith
      have hh : Real.exp 1 ≤ 4 := by
        rw [show (1:ℝ) = 1/2+1/2 by norm_num,Real.exp_add]
        nlinarith only [hb,Real.exp_pos (1/2)]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hh k
    have ht' : Real.exp (2*t) ≤ 1 := by
      rw [two_mul,Real.exp_add]
      exact mul_le_one₀ ht (Real.exp_pos _).le ht
    have hd := (mul_le_mul_of_nonneg_left hu (Real.exp_pos (-3*M)).le).trans
      (((le_div_iff₀ (by positivity : 0 < (4:ℝ)^k)).mp (h.trans hk)).trans ht')
    rw [← Real.exp_add,Real.exp_le_one_iff] at hd
    linarith only [hd]
  obtain ⟨l,hl⟩ := exists_nat_gt (3*M)
  let k := Nat.findGreatest (fun i => τ ≤ stage t i) l
  have hk : τ ≤ stage t k := Nat.findGreatest_spec (P := fun i => τ ≤ stage t i)
    (Nat.zero_le _) (hs.trans_eq (stage_top t).symm)
  have hkl : k < l := by exact_mod_cast (he _ hk).trans_lt hl
  have hn : stage t (k+1) < τ := lt_of_not_ge fun hh =>
    (not_le_of_gt (Nat.lt_succ_self k)) (Nat.le_findGreatest hkl hh)
  refine ⟨k,he k hk,fun i hi => hk.trans (stage_mono t hi),?_⟩
  apply (sq_le_sq₀ (width_pos _ _).le (by positivity)).mp
  rw [width_sq,stage_eq,mul_pow,Real.sq_sqrt hτ.le]
  change quarterTime t k < τ at hn
  linarith only [hτ,hn]

theorem terminal_micro {i : Cutoff} (hB : 0 < B) (hL : 0 ≤ L)
    (hN : 8*(L+B+1)+2 ≤ M) (hi : i.length = M) :
    Real.exp (-3*M) ≤ micro L B i := by
  rw [micro,le_div_iff₀ (by positivity)]
  have he : 8*(L+B+1) ≤ Real.exp (M-2) := by
    linarith only [hN,Real.add_one_le_exp (M-2)]
  refine (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [hi,Nat.floor_le i.length_pos.le]

end Critical.Shield.Spatial
