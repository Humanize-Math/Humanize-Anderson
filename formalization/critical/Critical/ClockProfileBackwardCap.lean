import Critical.ClockProfileInterfaceZero

/-! The physical stopping cap bounds the normalized first mode on every retained subarc. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}


open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}


variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))


open TwoLoop.Physical.Projection
variable {b : Visit (law P : Measure (Space Ω)) scope}


open TwoLoop.Physical TwoLoop.Return.Difference
variable {r : b.Retained} {j : ℕ} {t : ℝ}



variable {N c : ℝ}



def capAmount (rates : Contact.Rates) (φ : UnitTorusMollifier) (β J : ℝ) :=
  512*|rates.height φ β J| + 13

theorem raw_cap (h : ObservedRecord W φ q m L B J rates b.p b.j) (hj : j ≤ r.k)
    (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    |TwoLoop.Physical.amplitude r j t| ≤ |rates.height φ β J| *(64/b.p.i.length) := by
  have hc := hj.trans r.prior
  have he := h.2.2 j (Nat.lt_succ_of_le hc) t
    (scan_arc hc (retained_arc r hj ht))
  rw [heightAt,retained_field h.1.origin r hj ht] at he
  have h₀ : (coupling b.p.i.strength b.p.i.ε)^2 ≤ 64/b.p.i.length := by
    change (b.p.i.strength/Real.sqrt b.p.i.length)^2 ≤ _
    rw [div_pow,Real.sq_sqrt b.p.i.length_pos.le]
    exact div_le_div_of_nonneg_right
      ((pow_le_pow_left₀ b.p.i.coupling_pos.le
        (h.1.corridor.strength.trans (by linarith only [Real.pi_le_four] : 2*Real.pi ≤ 8))
        2).trans_eq (by norm_num)) b.p.i.length_pos.le
  rw [TwoLoop.Physical.amplitude,mul_right_comm,abs_mul,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_of_le_one_right (abs_nonneg _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Mass.pos t).le))).trans ?_
  exact he.le.trans (mul_le_mul (le_abs_self _) h₀ (sq_nonneg _) (abs_nonneg _))

theorem alpha_cap {G : KineticMatrix}
    (h : ObservedRecord W φ q m L B J rates b.p b.j) (hj : j ≤ r.k)
    (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (ha : b.p.a.ω = matrixSymbol G)
    (hb : (1/2)/b.p.i.length ≤ r.profile j t)
    (hg : 0 < Real.sqrt G.det) (hu : Real.sqrt G.det ≤ 2) :
    |α r j G t|+13 ≤ capAmount rates φ β J := by
  have hp := b.p.i.length_pos
  have hb₀ : 0 < r.profile j t := lt_of_lt_of_le (by positivity) hb
  have hB : 0 < TwoLoop.Physical.B r j G t := div_pos hb₀ hg
  have h₀ : 1/TwoLoop.Physical.B r j G t ≤ 8*b.p.i.length := by
    rw [TwoLoop.Physical.B,one_div,inv_div,div_le_iff₀ hb₀]
    linarith only [hu,(div_le_iff₀ hp).mp hb]
  have h₁ := mul_le_mul (raw_cap h hj ht) h₀
    (by positivity) (show 0 ≤ |rates.height φ β J| *(64/b.p.i.length) by positivity)
  rw [amplitude_eq ha hB,abs_mul,abs_of_pos hB,show |α r j G t| *TwoLoop.Physical.B r j G t*
    (1/TwoLoop.Physical.B r j G t) = |α r j G t| by field_simp] at h₁
  rw [show |rates.height φ β J| *(64/b.p.i.length)*(8*b.p.i.length) =
    512*|rates.height φ β J| by field_simp; ring] at h₁
  exact add_le_add_right h₁ 13

end Critical.Shield.Method
