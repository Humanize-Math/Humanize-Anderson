import PaperAlignment.FormActualLaw
import PaperAlignment.FormRemoveChoice

/-! Simultaneous sparsity for all inserted layers, including the latest, on raw white noise. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance actualSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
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




local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


variable {f : ℕ → Frame Ω m} {E : ℕ → Set (ℕ → Ω)}

namespace Removal

open Classical

def overflow (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L B : ℝ) (f : Frame Ω m) (D : ℝ) :=
  {u | ∃ (ho : f.a.Origin W φ (L+1) B) (hs : priorSafe f.a P (f.j+1))
    (j : Fin (f.j+1)), restore W u ∈ (f.visit ho hs).crowded W ho.regular j D}

private theorem support_poly (K : ℝ) (d k : ℕ) :
    ∀ᶠ L : ℝ in atTop, |K| * L*((3^4*L^(4*d))^k) ≤ Real.exp (L/2) := by
  let c : ℝ := |K| * (3^4)^k
  let p : ℕ := 1+4*d*k
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑p)
    (1/2) (by norm_num)).const_mul c
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with L hL
  rw [Real.rpow_natCast,show -(1/2)*L = -(L/2) by ring,Real.exp_neg,← mul_assoc,← div_eq_mul_inv] at hL
  refine le_trans (le_of_eq ?_) ((div_lt_one (Real.exp_pos _)).mp hL).le
  unfold c p
  rw [pow_add,pow_one,pow_mul L (4*d),mul_pow]
  ring

theorem sparse_cost (hp : m.Profiles) (hl : Tendsto (fun n => (f n).a.i.length) atTop atTop)
    (h : ∀ᶠ n in atTop, (f n).a.Origin W φ (L+1) B ∧ priorSafe (f n).a P ((f n).j+1))
    (p : ℝ) :
    ∃ D ≥ 0, ∀ᶠ n in atTop, (ν₀).real (overflow W φ L B (f n) D) ≤
      Real.exp (-(p+2)*(f n).a.i.length) := by
  obtain ⟨_,h₀,_⟩ := h.exists
  have hn : Tendsto (fun n => (f n).a.N) atTop atTop :=
    tendsto_atTop_mono' atTop (h.mono fun n hh =>
      (show (f n).a.i.length/2 ≤ (f n).a.N by linarith only [hh.1.high]))
      (hl.atTop_div_const (by norm_num : (0:ℝ) < 2))
  obtain ⟨A,hA,hp'⟩ := region_price_inclusive W φ m hp h₀.start.hl h₀.start.hb
  obtain ⟨k,hk⟩ := exists_nat_gt ((p+3)/(β/2))
  have hb : 0 < β := q.setup.beta
  have he : p+2 ≤ β/2*k - 1/2 := by
    linarith only [(div_lt_iff₀ (by positivity : 0 < β/2)).mp hk]
  let D := (k:ℝ)*(2*(A+1)+1)^4
  refine ⟨D,by unfold D; positivity,?_⟩
  filter_upwards [h,hn.eventually hp',hl.eventually (support_poly q.setup.loss.K 1 k)]
    with n hh hc hx
  let v := (f n).visit hh.1 hh.2
  let z := hh.1
  let F (j : Fin (v.j+1)) := restore W ⁻¹' v.crowded W z.regular j D
  have hsub : overflow W φ L B (f n) D ⊆ ⋃ j, F j := by
    rintro u ⟨_,_,j,hj⟩
    exact Set.mem_iUnion.mpr ⟨j,hj⟩
  have hlow : 0 ≤ v.p.N := by
    change 0 ≤ (f n).a.N
    linarith only [z.high,(f n).a.i.length_pos]
  have hj : ((v.j+1:ℕ):ℝ) ≤ |q.setup.loss.K| * v.p.i.length :=
    ((Nat.cast_le.mpr v.inside).trans v.p.r.count).trans
      (mul_le_mul (le_abs_self _) z.start.low hlow (abs_nonneg _))
  let C := (3^4*v.p.i.length^(4*1))^k
  let U := Real.exp (-(β/2*k)*v.p.i.length)
  have hc' (j : Fin (v.j+1)) : (ν₀).real (F j) ≤ C*U := by
    unfold F
    rw [v.restored_count z]
    exact hc v rfl z j (Nat.le_of_lt_succ j.isLt) (hh.2 j j.isLt) 1 k
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le F).trans
    ((Finset.sum_le_sum (fun j _ => hc' j)).trans ?_))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  have ht : 0 ≤ C := by have := v.p.i.length_pos; unfold C; positivity
  refine (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hj ht).trans hx)
    (show 0 ≤ U from (Real.exp_pos _).le)).trans ?_
  unfold U
  rw [← Real.exp_add,Real.exp_le_exp]
  change v.p.i.length / 2 + -(β/2*k)*v.p.i.length ≤ -(p+2)*v.p.i.length
  linarith only [mul_le_mul_of_nonneg_right he v.p.i.length_pos.le]

end Removal
end Critical.Shield.Alarm.Selection
