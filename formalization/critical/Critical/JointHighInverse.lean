import Critical.JointHighReading
import Critical.JointHighSequence
import FixedMass.RareWeakOperator

/-! Identification and uniform norm bound for the actual screened
resolvent at every admissible observation, including the final level. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K : ℝ}

def inverse (b : Look Ω m) (z : Space Ω) : UnitTorusOperator :=
  let T := green b.a.a (radiusTime b.x)
  T + T*courseField b.a b.j b.x z*T

theorem Valid.inverse_bound (h : b.Valid W φ L B J rates e K) (z : Space Ω) :
    ‖scaled (Real.exp b.x) (b.inverse z)‖ ≤ β⁻¹ ∧ Real.exp b.x ≤ Real.exp (-β*b.N) := by
  obtain ⟨M,p,r,d,ht,hp,hd,_,_,_,he⟩ := h.record
  let ξ := p.i.y*Real.sqrt p.G.det/p.i.length - 1
  have hj : b.j ≤ r.k := by have h' := h.level; rw [he] at h'; exact h'
  have hx : b.x ∈ r.arc b.j := by have h' := h.arc; rw [he] at h'; exact h'
  have hM : M = b.N := by rw [N,he]; exact p.size.length.symm
  let u := r.onArc hj hx
  let y := m.tapeContact W φ q p r d ht hp hd u b.j
  let v := m.data W φ p.i r b.j z
  have hh : y.field v = courseField b.a b.j b.x z := by
    rw [he]
    have h₀ := m.read_field W φ q p r d ht hp hd u z ξ
    change y.field v = courseField _ b.j (- -b.x) z at h₀
    rw [neg_neg] at h₀
    exact h₀
  have hS : y.S = (Real.exp b.x)^2 := by change (Real.exp (- -b.x))^2 = _; rw [neg_neg]
  have hG : green b.a.a (radiusTime b.x) = y.a.shortGreen y.s := by
    have ha : b.a.a = y.a := by rw [he]; rfl
    have hs : -y.s = b.x := neg_neg _
    rw [ha,← y.green_eq,hs]
  have hi : b.inverse z = y.G v := by
    have hh' : y.G v - y.a.shortGreen y.s = y.a.shortGreen y.s * y.field v * y.a.shortGreen y.s :=
      Contact.screened_expansion y.frozen_free (y.inverse _) (y.screened_add _)
    rw [inverse,← hh,hG,← hh',add_sub_cancel]
  constructor
  · have hh' : ‖y.G v‖ ≤ y.S/β := (y.solve v).choose_spec.2
    rw [hi,scaled,← hS]
    change ‖((y.S⁻¹:ℝ):ℂ) • y.G v‖ ≤ β⁻¹
    refine (norm_smul_le ((y.S⁻¹:ℝ):ℂ) (y.G v)).trans ?_
    rw [Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr y.positive).le]
    exact (mul_le_mul_of_nonneg_left hh' (inv_pos.mpr y.positive).le).trans_eq
      (by rw [div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ y.positive.ne',one_mul])
  · have hu : y.S ≤ Real.exp (-2*β*b.N) := by rw [← hM]; exact u.short
    rw [hS,← Real.exp_nat_mul,Real.exp_le_exp] at hu
    rw [Real.exp_le_exp]
    norm_num at hu
    linarith only [hu]

variable {v : ℕ → Look Ω m}

theorem radii (h : ∀ n, (v n).Valid W φ L B J rates e K)
    (hl : Tendsto (fun n => (v n).N) atTop atTop) (ω : ℕ → Space Ω) :
    Tendsto (fun n => Real.exp (v n).x) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => (Real.exp_pos _).le)
    (fun n => ((h n).inverse_bound (ω n)).2) ?_
  exact Real.tendsto_exp_atBot.comp (hl.const_mul_atTop_of_neg (neg_lt_zero.mpr q.setup.beta))

theorem matrices (h : ∀ n, (v n).Valid W φ L B J rates e K)
    (hl : Tendsto (fun n => (v n).N) atTop atTop) :
    ∃ (G : ℕ → KineticMatrix) (hG : ∀ n, matrixCube (G n) (1/8)),
      Tendsto G atTop (𝓝 1) ∧ ∀ n, (v n).a.a = matrixHeat (G n) (hG n) := by
  choose G hG h using fun n => (h n).record.matrix
  refine ⟨G,hG,?_,fun n => (h n).2.1⟩
  have ht : Tendsto (fun n => 1/Real.sqrt (v n).N) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply,Real.sqrt_inv,Real.sqrt_zero,one_div] using hl.inv_tendsto_atTop.sqrt
  change Tendsto (fun n i j => G n i j) atTop (𝓝 fun i j => (1:KineticMatrix) i j)
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => by
    rw [Real.norm_eq_abs]
    exact (h n).1 i j) ht

end PointCut.Look
end Critical.Shield.Method
