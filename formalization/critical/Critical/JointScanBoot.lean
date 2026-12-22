import Critical.JointScanMoment
import Critical.JointScanMultiplier
import Critical.JointScanJumps
import Critical.AlarmMassBaseWindow

/-! Initial quadratic correction, on the very same tape and matrix
trajectory used for the pre-insertion readings. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Decay
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 720000


open Scan Mass
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {c H D κ : ℝ} {p : Course (Space Ω) m}


def start (v : Visit (law P : Measure (Space Ω)) scope) := (full v).logRadius 0

def first (v : Visit (law P : Measure (Space Ω)) scope) (z : Space Ω) : UnitTorusOperator :=
  (full v).field 0 (start v) z + (v.p.pre 0).V z

theorem start_region (v : Visit (law P : Measure (Space Ω)) scope) :
    start v ∈ Icc ((full v).logRadius 0) ((full v).logRadius (0+1)) :=
  left_mem_Icc.mpr ((full v).ordered _ (Nat.zero_le _))

theorem start_sq (v : Visit (law P : Measure (Space Ω)) scope) :
    (Real.exp (start v))^2 = v.p.τ := ((full v).time 0).trans v.p.r.start

theorem multiplier (h : p.Born W φ L B c) (z : Space Ω) :
    (p.pre 0).V z = -clip p.i B c (m.data W φ p.i p.r 0 z) ∧
    (p.pre 0).V z = -initialEffectivePotential B p.i.strength p.i.ε (c-1)
      (Resampling.field φ (Seed.copy W 0) p.i z) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := h
  exact ⟨rfl,rfl⟩

theorem start_small (h : v.p.Born W φ L B c) :
    Real.exp (start v) ≤ v.p.i.ε ∧
      (Real.exp (start v))^2 * (B/v.p.i.ε^2 + |c-1|) ≤ 1 := by
  have hh := h.origin.start
  have hc : |c-1| ≤ L/v.p.i.ε^2 := by
    generalize he : v.p = p at h ⊢
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hm,_,rfl⟩ := h
    exact hm
  have he := (start_sq v).trans h.time
  constructor
  · exact le_of_sq_le_sq (he.trans_le (micro_sq_le hh.hl hh.hb v.p.i)) v.p.i.positive.le
  · rw [he,add_comm]
    exact (mul_le_mul_of_nonneg_left (add_le_add_right hc (B/v.p.i.ε^2))
      (micro_pos hh.hl hh.hb v.p.i).le).trans
      ((micro_bound hh.hl hh.hb v.p.i).trans (by norm_num : (1:ℝ)/8 ≤ 1))

theorem amplitude (h : v.p.Born W φ L B c)
    (hs : v.p.i.strength ≤ 2*Real.pi) (hc : |c-1| *v.p.i.ε^2*Real.sqrt v.p.i.length ≤ H) :
    (coupling v.p.i.strength v.p.i.ε + (Real.exp (start v))^2 * |c-1|)^2 ≤
      (2*Real.pi+H)^2 / v.p.i.length := by
  let i := v.p.i
  have hl := Real.sqrt_pos.mpr i.length_pos
  have he : (Real.exp (start v))^2 * |c-1| ≤ H/Real.sqrt i.length := by
    rw [le_div_iff₀ hl,mul_comm _ |c-1|]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.exp_pos _).le (start_small h).1 2) (abs_nonneg _)) hl.le).trans hc
  have hg : coupling i.strength i.ε ≤ 2*Real.pi/Real.sqrt i.length :=
    div_le_div_of_nonneg_right hs hl.le
  have hg' : 0 ≤ coupling i.strength i.ε := div_nonneg i.coupling_pos.le hl.le
  have ha := add_le_add hg he
  rw [← add_div] at ha
  exact (pow_le_pow_left₀ (add_nonneg hg' (by positivity)) ha 2).trans_eq
    (by rw [div_pow, Real.sq_sqrt i.length_pos.le])

theorem transfer (h : v.p.Origin W φ L B) (hk : Slope (10*q.setup.δ) κ)
    (hu : Real.exp (start v) ≤ 1) (hπ : 2*Real.pi*Real.exp (start v) ≤ 1)
    (z : Space Ω) :
    ((full v).medium h (Nat.zero_le _) (start_region v) z).Transfer (Real.exp (start v)) κ := by
  let p := (full v).medium h (Nat.zero_le _) (start_region v) z
  have hp : Decay.Prepared p.U (Real.exp (start v)) heatCost := by
    rw [show p.U = _ from ((full v).medium_eq h (Nat.zero_le _) (start_region v) z).1]
    exact h.prepared ((Nat.zero_le _).trans_lt v.inside) z (Real.exp_pos _)
      ((full v).interval (start_region v)).1
  obtain ⟨G,hG,hd,ha⟩ := h.represent 0
  have he {d : Kinetic} {a : RealAxis.HeatSymbol}
      (p : Medium a d ((Real.exp (start v))^2) (10*q.setup.δ))
      (hd : d = matrixKinetic G hG) (ha : a = matrixHeat G hG)
      (hp : Decay.Prepared p.U (Real.exp (start v)) heatCost) :
      p.Transfer (Real.exp (start v)) κ := by
    subst d a
    exact hk.2 (Real.exp_pos _) hu hπ hG p hp
  exact he p hd ha hp

theorem first_eq (h : v.p.Born W φ L B c) (z : Space Ω) :
    let U := initialEffectivePotential B v.p.i.strength v.p.i.ε (c-1)
      (Resampling.field φ (Seed.copy W 0) v.p.i z)
    first v z = U * ((full v).medium h.origin (Nat.zero_le _) (start_region v) z).step.R * U := by
  intro U
  have he := (full v).medium_eq h.origin (Nat.zero_le _) (start_region v) z
  rw [first,← he.2,Medium.effective]
  generalize ((full v).medium h.origin (Nat.zero_le _) (start_region v) z).step.R = R
  simp only [he.1,(multiplier h z).2,neg_mul,mul_neg,neg_neg]
  unfold U
  abel

end Critical.Shield.Alarm.OffBall.Source.Boot
