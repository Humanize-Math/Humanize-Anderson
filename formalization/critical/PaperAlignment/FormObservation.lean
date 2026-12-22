import PaperAlignment.FormCentreResult

/-! A physical prefix stops on either closed face. No index of a preceding grid cell is required. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance obsFaceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J L T : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange} {a : Course (Space Ω) m}
  {k j : ℕ}
open Method.Vary OffBall.Source Mass.Force Scan Contact.HeatBudget MeanPath


open OffBall
variable {H p : ℝ}

structure Observation (Ω : Type) [MeasurableSpace Ω] (m : Method q.setup) where
  a : Course (Space Ω) m
  k : ℕ
  x : ℝ
  last : k ≤ a.r.k
  onArc : x ∈ a.r.arc k

namespace Observation

variable (o : Observation Ω m)

def cap (P : ProbabilityMeasure Ω) (φ : UnitTorusMollifier) (rates : Contact.Rates) (J : ℝ) :=
  let t := coupling o.a.i.strength o.a.i.ε
  nearCap o.a P (rates.height φ β J * t^2) t o.k o.x

def radius := Real.exp o.x

theorem positive : 0 < o.radius := Real.exp_pos _

theorem micro_le (hl : 0 ≤ L) (hb : 0 < B) (i : Cutoff) :
    2*micro L B i ≤ i.ε^2 := by
  have hh : Real.exp (-2*((⌊i.length⌋₊:ℝ)+1)) ≤ i.ε^2 := by
    have hc := congrArg (fun z : ℝ => z⁻¹) (Seed.inv_sq i)
    simp only [one_div,inv_inv,← Real.exp_neg] at hc
    rw [hc]
    apply Real.exp_le_exp.mpr
    linarith only [Nat.lt_floor_add_one i.length]
  have hd : 2 ≤ 8*(L+B+1) := by linarith
  rw [micro,← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hd (sq_nonneg _))

theorem inserted (h : o.a.Origin W φ L B) (he : o.a.i.ε/o.radius < 1) :
    0 < o.k := by
  have hv : o.radius ≤ o.a.i.ε → False :=
    fun hu => not_le_of_gt he ((one_le_div o.positive).mpr hu)
  by_contra! hz
  have hz' : o.k = 0 := Nat.eq_zero_of_le_zero hz
  have h₀ := (ArcRead.timing o.last o.onArc).2.1
  rw [hz',o.a.r.start] at h₀
  have ht : 2*o.a.τ ≤ o.a.i.ε^2 := by
    generalize o.a = a at h ⊢
    obtain ⟨_,i,_,_,_,_,_,_,_,start,_,_,_,rfl⟩ := h
    exact micro_le start.hl start.hb i
  have hp : 0 < o.a.τ := o.a.r.start ▸ o.a.r.pos 0
  apply hv
  exact le_of_sq_le_sq (h₀.trans ((mul_le_mul_of_nonneg_right
    (by linarith only [q.setup.small] : 1+10*q.setup.δ/2 ≤ 2) hp.le).trans ht)) o.a.i.positive.le

def frame (h : 0 < o.k) (y : UnitTorus) : Frame Ω m :=
  ⟨o.a,o.k-1,show o.k-1 < o.a.r.k by have := o.last; omega,
    (o.a.r.tiles (o.k-1)).label y⟩

theorem equation (h : 0 < o.k) (y : UnitTorus) :
    (o.frame h y).j+1 = o.k := Nat.sub_add_cancel h

theorem distance (h : 0 < o.k) (y : UnitTorus) :
    dist y (o.frame h y).center ≤ o.radius := by
  refine ((o.a.r.tiles (o.k-1)).near y).trans ?_
  rw [Nat.sub_add_cancel h]
  exact Real.sqrt_le_iff.mpr ⟨o.positive.le,(ArcRead.timing o.last o.onArc).1⟩

theorem admitted (h : 0 < o.k) (y : UnitTorus) (ha : AdmissibleRecord W φ q m L B J o.a)
    (hc : o.cap P φ rates J) :
    (o.frame h y).admitted W φ L B J rates ∧
      FinalRow.AtCap φ rates P J (o.frame h y) o.x := by
  have hv : FinalRow.AtCap φ rates P J (o.frame h y) o.x := by
    unfold FinalRow.AtCap
    rw [o.equation]
    exact hc
  exact ⟨⟨ha,hv.1⟩,hv⟩

end Observation
end Critical.Shield.Alarm.Selection
