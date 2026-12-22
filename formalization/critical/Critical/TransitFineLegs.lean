import Critical.TransitFineTime

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFineLegsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


namespace Sparse
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "ht₀" => fineTime_pos s x
local notation "C₀" => (ratio A/Contact.S (a₀))

include p r h in
theorem fine_blur (ha : Threshold q 0 (5*A/4)) (ha' : 4000000 ≤ A)
    (hx : -A/88 ≤ x) (hy' : y ≤ 0) {l : ℕ} (hi : i₀ ≤ l) (hl : l < j₀)
    {T U : UnitTorusOperator} (hd : U = T ∨ U = T.adjoint)
    {f : UnitTorusL2} (hf : Prefilter (ht₀) (ceiling A) (leakage n₀) f) :
    ∀ᵐ u ∂(volume : Measure UnitTorus), ‖blur s l (U f) u‖ ≤
      readingCost (ht₀) n₀ (ceiling A) (leakage n₀) T := by
  have ht := s.grid.pos (l+1)
  have hn := s.rolling_good.2.1.1
  let t := s.grid.t (l+1)/n₀^2
  have h₁ : 2*t ≤ 1 := by
    have hu : s.grid.t (l+1) ≤ 1 :=
      ((s.grid.increasing hl p.bound).trans (s.grid.onArc p.bound p.arc).before).trans
        (show (a₀).S ≤ 1 by rw [p.contact_exp h,Real.exp_le_one_iff];linarith only [hy'])
    unfold t
    rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hn),one_mul]
    have hi : 2 ≤ n₀ := by linarith only [Nat.lt_floor_add_one A,ha']
    nlinarith only [hu,hi]
  have h₂ : 2*fineTime A x ≤ t := fineTime_later r h hi (hl.trans_le p.bound)
  have h₃ : fineTime A x < t := by linarith only [h₂,ht₀]
  refine filtered_blur ht hn hd hf h₃ ?_
  intro u
  exact ⟨fine_vector (s:=s) ha ha' hx _ (by change t - fineTime A x ≤ 1;linarith only [h₁,ht₀])
    (by change fineTime A x ≤ t - fineTime A x;linarith only [h₂]) _,
    fine_vector (s:=s) ha ha' hx _ h₁ (by linarith only [h₂,ht₀]) _⟩

theorem fine_pull (ha : Threshold q 0 (5*A/4)) (ha' : 4000000 ≤ A)
    (hx : -A/88 ≤ x) (hx' : x ≤ -A/90) (hy : -A/100 ≤ y) (hy' : y ≤ 0)
    (z : ℕ → Ω) (u : UnitTorus) :
    let e := physicalHeatVector (L := 1) (warm_pos (a₀).positive) u
    Prefilter (ht₀) (ceiling A) (leakage n₀) (pull (a₀) (b₀) z e) := by
  have hi : i₀ ≤ j₀ := p.face_le (by linarith only [s.pos,hx',hy])
  have ht : fineTime A x ≤ s.grid.t i₀/n₀^2 := by
    linarith only [fineTime_start r h,ht₀]
  have hb : fineTime A x ≤ (b₀).S/16 := fineTime_le r h (by linarith)
  have hu : (a₀).S ≤ 1 := by rw [p.contact_exp h,Real.exp_le_one_iff];linarith
  have hh : 2*(b₀).S ≤ (a₀).S := by
    rw [r.contact_exp h,p.contact_exp h]
    refine (mul_le_mul_of_nonneg_right
      (show 2 ≤ Real.exp 1 by linarith only [Real.add_one_le_exp 1]) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [hx',hy,ha']
  have hl : fineTime A x < (a₀).S/16 := by linarith only [hb,hh,(a₀).positive]
  have hc t : ‖physicalHeatVector (L:=1) (sub_pos.mpr hl) t‖ ≤ C₀ := by
    refine (ha.vector (sub_pos.mpr hl) (by linarith only [hu,ht₀]) t).trans ?_
    refine (mul_le_mul_of_nonneg_left (inv_anti₀ (by have := (a₀).positive; positivity :
      0 < (a₀).S/32) (by linarith only [hh,hb] :
        (a₀).S/32 ≤ (a₀).S/16 - fineTime A x)) (by have := ha.lower; linarith)).trans_eq ?_
    unfold ratio
    ring
  obtain ⟨h₁,h₂⟩ := suffix_price p r h ha (by linarith) hx hx' hy hy' (k:=i₀) le_rfl
  exact (legs p r h (ht₀) hi ht hl hb hc z u).1.mono h₁ h₂

theorem both_legs (ha : Threshold q 0 (5*A/4)) (ha' : 4000000 ≤ A)
    (hx : -A/88 ≤ x) (hx' : x ≤ -A/90) (hy : -A/100 ≤ y) (hy' : y ≤ 0)
    (z : ℕ → Ω) (u : UnitTorus) (l : ℕ) :
    let e := physicalHeatVector (L := 1) (warm_pos (a₀).positive) u
    Prefilter (ht₀) (ceiling A) (leakage n₀) (leftLeg p r h z l e) ∧
    Prefilter (ht₀) (ceiling A) (leakage n₀) (rightLeg p r h z l e) := by
  obtain ⟨hu,hv⟩ := prepared p r h ha (by linarith) hx hx' hy hy' z u
  have hb := fineTime_le r h (by linarith)
  unfold leftLeg rightLeg
  split
  · exact ⟨hu.earlier (ht₀) hb, fine_pull p r h ha ha' hx hx' hy hy' z u⟩
  exact ⟨hv.earlier (ht₀) hb,hu.earlier (ht₀) hb⟩

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
