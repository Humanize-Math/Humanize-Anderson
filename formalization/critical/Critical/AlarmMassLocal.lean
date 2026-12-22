import Critical.AlarmMassRegional
import Critical.AlarmSplice

/-! Two local surrogates obtained by splicing the actual tape.
Every auxiliary field is refreshed together with the base field.
The truncation radius is chosen separately for each pair of cells. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Method Function
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  {j : ℕ} {w M E L D κ : ℝ} {p : Cover w} {T : Space Ω → ℝ}

theorem separated_pair (hj : j < r.k) {x y : UnitTorus} {R : ℝ} (hr : 0 < R)
    (hu : 2*(R+R+m.padding φ i r j) < dist x y)
    {f g : Tape j → ℝ} (hf : Measurable f) (hg : Measurable g) :
    IndepFun (fun z => f (splice x R R (m.data W φ i r j z)))
      (fun z => g (splice y R R (m.data W φ i r j z))) (supply P) := by
  let c (a : Bool) := if a then x else y
  let Y (a : Bool) := if a then f else g
  let A (a) := Metric.closedBall (c a) (R+R)
  let U (a) := Metric.closedBall (c a) (R+R+m.padding φ i r j)
  let F (a) (u : Tape j) := Y a (splice (c a) R R u)
  have he : iIndepFun (fun a z => F a (m.data W φ i r j z)) (supply P) := by
    refine separated_groups W φ i m r j hj A U
      (fun _ => Metric.isClosed_closedBall.isCompact) ?_ ?_ F ?_ ?_
    · intro a z hz u hu'
      exact Metric.mem_closedBall.mpr ((dist_triangle u z _).trans
        ((add_le_add (Metric.mem_closedBall.mp hu') (Metric.mem_closedBall.mp hz)).trans
          (add_comm _ _).le))
    · intro a b hab
      have hh : dist (c a) (c b) = dist x y := by
        cases a <;> cases b <;> simp [c,dist_comm] at hab ⊢
      refine Set.disjoint_left.mpr fun z ha hb => ?_
      have ht := dist_triangle (c a) z (c b)
      rw [hh,dist_comm (c a)] at ht
      linarith only [hu,ht,Metric.mem_closedBall.mp ha,Metric.mem_closedBall.mp hb]
    · intro a
      have hh : Measurable (Y a) := by cases a; exact hg; exact hf
      exact hh.comp (measurable_splice _ _ _)
    · intro a u v h
      exact congrArg (Y a) (splice_congr hr h)
  exact he.indepFun (show true ≠ false by decide)

structure LocalCells (j : ℕ) (p : Cover w) (T : Space Ω → ℝ) (M E L D κ : ℝ) where
  layer : j < r.k
  lower : 0 < w
  upper : w ≤ 1
  cost : 0 ≤ M
  small : 0 ≤ E
  size : 0 ≤ L
  sep : 0 < D
  decay : 0 < κ
  pad : 8*m.padding φ i r j ≤ D*w
  F : Fin p.n → Tape j → ℝ
  sum : ∀ z, T z = w^2 * ∑ a, F a (m.data W φ i r j z)
  meas : ∀ a, Measurable (F a)
  bound : ∀ a u, |F a u| ≤ L
  moment : ∀ a, (∫ z, (F a (m.data W φ i r j z))^2 ∂(supply P)) ≤ M
  localize : ∀ a R, D*w/8 ≤ R → ∀ u v : Tape j,
    (∀ l, ∀ x ∈ testing R (p.center a), (u l x).re = (v l x).re) →
    |F a u - F a v| ≤ E * Real.exp (-κ*(R/w))

namespace LocalCells
variable {W φ i m r} {j : ℕ} (h : LocalCells W φ i m r j p T M E L D κ)

def regions : Regions p (supply P) T M (E * Real.exp (-(κ/16)*D)) L D (κ/16) where
  lower := h.lower
  upper := h.upper
  cost := h.cost
  small := mul_nonneg h.small (Real.exp_pos _).le
  size := h.size
  sep := h.sep
  decay := by have := h.decay; positivity
  F a z := h.F a (m.data W φ i r j z)
  sum := h.sum
  meas a := (h.meas a).comp (m.data_measurable W φ i r j)
  bound a z := h.bound a _
  moment := h.moment
  far a b hab := by
    let x := p.center a
    let y := p.center b
    let R := dist x y / 8
    have hh : D*w ≤ dist x y := hab
    have hp : 0 < dist x y := lt_of_lt_of_le (mul_pos h.sep h.lower) hh
    have hr : 0 < R := by unfold R; positivity
    have hd : 2*(R+R+m.padding φ i r j) < dist x y := by
      unfold R
      linarith only [h.pad,hh,hp]
    let F (a) (z) := h.F a (splice (p.center a) R R (m.data W φ i r j z))
    have hm (a) : Measurable (F a) :=
      (h.meas a).comp ((measurable_splice _ _ _).comp (m.data_measurable W φ i r j))
    have he (k) (z) : |h.F k (m.data W φ i r j z) - F k z| ≤
        E * Real.exp (-(κ/16)*D) * Real.exp (-(κ/16)*(dist x y/w)) := by
      refine (h.localize k R (div_le_div_of_nonneg_right hh (by norm_num))
        (m.data W φ i r j z) _ (splice_inner hr _)).trans ?_
      rw [mul_assoc,← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) h.small
      have he := mul_le_mul_of_nonneg_left ((le_div_iff₀ h.lower).mpr hh) h.decay.le
      rw [show -κ*(R/w) = -(κ/8)*(dist x y/w) by unfold R; ring]
      linarith only [he]
    exact ⟨F a,F b,hm a,hm b,separated_pair W φ i m r h.layer hr hd (h.meas a) (h.meas b),
      (fun _ => h.bound a _),(fun _ => h.bound b _),he a,he b⟩

end LocalCells
end Critical.Shield.Alarm.Mass
