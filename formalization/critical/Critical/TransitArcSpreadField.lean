import Critical.TransitArcSpreadFar
import Critical.AlarmMassPacking

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 210000

open Shield.Alarm.Mass ProbabilityTheory Seed

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A B C D E w κ ρ : ℝ} {F G X Y : Ω → ℝ} {b : Seed.Cover w}

variable {f : Fin b.n → Ω → ℝ}

def clusterCost (D κ : ℝ) := (2*D+1)^4 + 2*packing κ + 2

def clusterTail (w κ r : ℝ) := Real.exp (-κ*(r/w)) + w^4

structure Clustered (μ : Measure Ω) [IsProbabilityMeasure μ] (b : Seed.Cover w)
    (f : Fin b.n → Ω → ℝ) (A D κ : ℝ) : Prop where
  positive : 0 ≤ A
  deviation : ∀ i, SpreadAt μ (f i) A
  far : ∀ i j, D*w ≤ dist (b.center i) (b.center j) →
    ∃ U V : Ω → ℝ, IndepFun U V μ ∧ SpreadAt μ U A ∧ MemLp V 2 μ ∧
      SpreadAt μ (f i-U) (A*clusterTail w κ (dist (b.center i) (b.center j))) ∧
      SpreadAt μ (f j-V) (A*clusterTail w κ (dist (b.center i) (b.center j)))

theorem Clustered.row (h : Clustered μ b f A D κ) (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < D)
    (hk : 0 < κ) (i : Fin b.n) : (∑ j, cov μ (f i) (f j)) ≤ A^2*clusterCost D κ := by
  let f₀ := fun j => cov μ (f i) (f j) - 2*A^2*w^4
  have hh : (∑ j, f₀ j) ≤ A^2*(2*D+1)^4 + (2*A^2)*packing κ := by
    refine row_cost b hw hu hk hd (sq_nonneg _) (by positivity) (b.center i) _ ?_ ?_
    · intro j
      refine (sub_le_self _ (by positivity : 0 ≤ 2*A^2*w^4)).trans ?_
      exact ((le_abs_self _).trans ((h.deviation i).covariance (h.deviation j))).trans_eq
        (sq _).symm
    intro j hj
    obtain ⟨U,V,hi,hu,hv,he,hg⟩ := h.far i j hj
    refine sub_le_iff_le_add.mpr (((h.deviation i).far (h.deviation j) hu hv hi he hg).trans_eq ?_)
    unfold clusterTail
    ring
  unfold f₀ at hh
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  have he := mul_le_mul_of_nonneg_left (b.number hw hu) (by positivity : 0 ≤ 2*A^2)
  unfold clusterCost
  linarith only [hh,he]

theorem Clustered.total (h : Clustered μ b f A D κ) (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < D)
    (hk : 0 < κ) (hr : 0 ≤ ρ) (hc : A^2*clusterCost D κ ≤ ρ^2)
    (hs : ∀ z, X z = w^2 * ∑ i, f i z) : SpreadAt μ X ρ := by
  have hm (i) := (h.deviation i).mem
  have hh : MemLp (fun z => ∑ i, f i z) 2 μ :=
    memLp_finset_sum _ (f:=f) (fun i _ => hm i)
  have he : X = fun z => w^2 * ∑ i, f i z := funext hs
  have hx : MemLp X 2 μ := by rw [he]; exact hh.const_mul _
  refine ⟨hx,hr,?_⟩
  rw [← cov_self hx,he,cov_scale_left,cov_scale_right,← mul_assoc,← pow_add,cov_finite hm hh]
  have hr' (i) : cov μ (f i) (fun z => ∑ j, f j z) ≤ ρ^2 := by
    rw [cov_swap,cov_finite hm (hm i)]
    refine le_trans (le_of_eq ?_) ((h.row hw hu hd hk i).trans hc)
    exact Finset.sum_congr rfl fun j _ => cov_swap _ _ _
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hr' i))
    (by positivity : 0 ≤ w^(2+2))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
    mul_comm (w^(2+2))]
  exact mul_le_of_le_one_left (sq_nonneg _) (b.number hw hu)

end Critical.LinearFlow.Meter
