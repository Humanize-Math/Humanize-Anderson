import Critical.FastDropRegion

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Coordinates Topology Shield.Alarm.Mass
open scoped NNReal
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N K W δ D ξ A B s t : ℝ} {a : Kinetic} {X Y T U X' T' : Ω → ℝ}

open Seed Shield.Method.Vary ProbabilityTheory

namespace Drop
variable {V : Ω → ℝ} {E : ℝ}

theorem centered_square (h : MemLp X 2 μ) (hc : (∫ z, (X z)^2 ∂μ) ≤ A^2) :
    cov μ X X ≤ A^2 := by
  rw [cov_self h]
  simpa only [sub_zero] using (variance_from_square h 0).trans (by simpa only [sub_zero] using hc)

theorem remote (x : MemLp X 2 μ) (y : MemLp Y 2 μ) (u : MemLp U 2 μ)
    (v : MemLp V 2 μ) (hi : IndepFun U V μ) (hk : 0 < K) (he : 0 < E)
    (hy : (∫ z, (Y z)^2 ∂μ) ≤ K^2) (hu : (∫ z, (U z)^2 ∂μ) ≤ K^2)
    (h₁ : (∫ z, (X z-U z)^2 ∂μ) ≤ E^2)
    (h₂ : (∫ z, (Y z-V z)^2 ∂μ) ≤ E^2) : cov μ X Y ≤ 2*K*E := by
  have ha := cov_product (x.sub u) y he hk (centered_square (x.sub u) h₁)
    (centered_square y hy)
  have hb := cov_product (y.sub v) u he hk (centered_square (y.sub v) h₂)
    (centered_square u hu)
  have hz : cov μ V U = 0 := by
    exact sub_eq_zero.mpr (hi.symm.integral_mul_of_integrable
      (v.integrable one_le_two) (u.integrable one_le_two))
  rw [cov_diff x u y,cov_swap μ U Y] at ha
  rw [cov_diff y v u,hz] at hb
  linarith only [(abs_le.mp ha).2,(abs_le.mp hb).2]

theorem finite_cov {ι : Type} [Fintype ι] {F : ι → Ω → ℝ}
    (h : ∀ i, MemLp (F i) 2 μ) :
    cov μ (fun z => ∑ i, F i z) (fun z => ∑ i, F i z) =
      ∑ i, ∑ j, cov μ (F i) (F j) := by
  have hm (i j) : Integrable (fun z => F i z * F j z) μ :=
    (h i).integrable_mul (h j)
  have hs (i) : Integrable (fun z => ∑ j, F i z * F j z) μ :=
    integrable_finset_sum _ (fun j _ => hm i j)
  simp only [cov,Finset.sum_mul_sum,integral_finset_sum _ (fun i _ => hs i),
    integral_finset_sum _ (fun i _ => (h i).integrable one_le_two),
    integral_finset_sum _ (fun j _ => hm _ j), Finset.sum_sub_distrib]

variable {ρ : ℝ} {d : GridDrop.Budget ρ} {p : Cover ρ}
  {F : Fin p.n → Ω → ℝ}

def tail (d : GridDrop.Budget ρ) (r : ℝ) :=
  d.E * Real.exp (-(d.κ/16)*d.H) * Real.exp (-(d.κ/16)*(r/ρ))

structure Remote (d : GridDrop.Budget ρ) (p : Cover ρ) (μ : Measure Ω)
    (F : Fin p.n → Ω → ℝ) : Prop where
  positive : 0 < d.K
  fee : 0 < d.E
  meas : ∀ i, Measurable (F i)
  bound : ∀ i z, |F i z| ≤ d.K
  fourth : ∀ i, (∫ z, (F i z)^4 ∂μ) ≤ d.U
  far : ∀ i j, d.H*ρ ≤ dist (p.center i) (p.center j) →
    ∃ U V : Ω → ℝ, MemLp U 2 μ ∧ MemLp V 2 μ ∧ IndepFun U V μ ∧
      (∫ z, (U z)^2 ∂μ) ≤ d.K^2 ∧
      (∫ z, (F i z-U z)^2 ∂μ) ≤ (tail d (dist (p.center i) (p.center j)))^2 ∧
      (∫ z, (F j z-V z)^2 ∂μ) ≤ (tail d (dist (p.center i) (p.center j)))^2

namespace Remote

theorem mem (h : Remote d p μ F) (i) : MemLp (F i) 2 μ :=
  MemLp.of_bound (h.meas i).aestronglyMeasurable d.K
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact h.bound i z)

theorem row (h : Remote d p μ F) (h₁ : ∀ i, (∫ z, (F i z)^2 ∂μ) ≤ d.second) (i) :
    ∑ j, cov μ (F i) (F j) ≤ d.cost := by
  have hK := h.positive
  have hE := h.fee
  have hs : 0 ≤ d.second := by
    have := d.moment
    have := d.level
    have := d.rare
    unfold GridDrop.Budget.second
    positivity
  have hκ := d.decay
  refine row_cost p d.lower d.upper (by positivity) d.sep (by positivity)
    (by positivity) (p.center i) _ (fun j => cov_near (h.mem i) (h.mem j) (h₁ i) (h₁ j)) ?_
  intro j hj
  obtain ⟨U,V,hu,hv,hi,hb,hl,hr⟩ := h.far i j hj
  have hy : (∫ z, (F j z)^2 ∂μ) ≤ d.K^2 := by
    refine le_trans (integral_mono (h.mem j).integrable_sq (integrable_const (d.K^2)) ?_) ?_
    · intro z
      exact sq_le_sq.mpr ((h.bound j z).trans (le_abs_self _))
    simp
  refine (remote (h.mem i) (h.mem j) hu hv hi hK (by unfold tail; positivity)
    hy hb hl hr).trans ?_
  unfold tail
  ring_nf
  all_goals gcongr; norm_num

end Remote
end Drop
end Critical.LinearFlow.Meter

