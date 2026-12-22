import Critical.TransitArcLegTwins
import Critical.TransitArcMeanKernel
import Critical.TransitArcLegDecay
import Critical.TransitArcLegFlatBudget
import Critical.TransitArcMeanWaves

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 350000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcMeanPointSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm Shield.Alarm.Mass Shield.Alarm.OffBall Seed ProbabilityTheory
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {F G : (ℕ → Ω) → E₀} {t w A B K D κ R : ℝ} {b : Seed.Cover w}
local notation "ν₀" => Seed.product P

open Tangent.Even Trajectory.FirstContact.Outer.Modulation
local notation "μ₀" => (Seed.product P : Measure (ℕ → Ω))
variable {f : Fin b.n → (ℕ → Ω) → E₀}

open RealAxis
variable {a₀ : HeatSymbol} {a L : Coordinates.Kinetic} {s η σ N Z : ℝ}
  {p : Seed.Cover (Real.sqrt t)} {d : Modes.Sample (ℕ → Ω)} {Q : (ℕ → Ω) → Op}



open TwoLoop.Return.Difference Trajectory.Body
variable {ξ : ℝ}


variable {r : ℝ} {hr : 0 < r}

def MeanRows (p : Seed.Cover w) (hr : 0 < r) (Q : (ℕ → Ω) → Op) (P : ProbabilityMeasure Ω)
    (A κ : ℝ) :=
  ∀ i j, KernelMoments (Seed.product P) hr Q (p.center i) (p.center j) w 4 (rowPrice p i j κ A/blockScale w)

theorem MeanRows.pairs (h : MeanRows p hr Q P A κ)
    (ht : 0 < t) (ha : 0 ≤ A) (hb : 0 ≤ B) (hk : 0 ≤ K) (hs : A ≤ t*(B*K)) :
    ∃ Y : Fin p.n → Fin p.n → (ℕ → Ω) → ℝ, (∀ i j, Energy ν₀ (Y i j) K) ∧
      ∀ᵐ z ∂μ₀, PairDecay p (padded hr (Q z)) (2*κ) B (fun i j => Y i j z) := by
  have hw := Real.sqrt_pos.mpr ht
  let c := fun i j => Real.exp (-(2*κ)*(dist (p.center i) (p.center j)/Real.sqrt t))
  have h₀ (i j) : ∃ f : (ℕ → Ω) → ℝ, Energy ν₀ f K ∧
      ∀ᵐ z ∂μ₀, Real.sqrt (kernelPower (p.center j) (p.center i) (Real.sqrt t) hr (Q z)) ≤
        B*c i j*f z := by
    have hc : 0 ≤ c i j := (Real.exp_pos _).le
    have hn : 0 ≤ rowPrice p j i κ A := mul_nonneg ha (Real.exp_pos _).le
    refine (h j i).split hw (div_nonneg hn (by unfold blockScale; positivity)) hk
      (mul_nonneg hb hc) (row_cancel ht hn ?_)
    rw [rowPrice,dist_comm (p.center j)]
    exact (mul_le_mul_of_nonneg_right hs hc).trans_eq (by ring)
  choose Y hY he using h₀
  refine ⟨Y,hY,?_⟩
  have hall := ae_all_iff.mpr (fun i => ae_all_iff.mpr (he i))
  filter_upwards [hall] with z hz
  intro i j u v hu hv
  refine (kernel_pair hr (Q z) hu hv).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((hz i j).trans_eq ?_) (norm_nonneg _)) (norm_nonneg _))
  exact mul_right_comm _ _ _

theorem MeanRows.cost (ht : 0 < t) (hu : t ≤ 1) (hr : 0 < t/512) (hk : 0 < κ)
    (hσ : 0 ≤ σ) (hc : 0 ≤ K) (hK : K ≤ legLimit ξ N)
    (hw : FlatWindow κ ξ N)
    (h₁ : MeanRows p hr Q P (K*(t*σ)) κ) :
    ∀ i j, ∃ f : (ℕ → Ω) → ℝ, Integrable f μ₀ ∧ (∫ z, f z ∂μ₀) ≤ N^ξ*σ ∧
      ∀ᵐ z ∂μ₀, MeanLow t i j (Q z) (f z) := by
  obtain ⟨X,hx,hx'⟩ := h₁.pairs (K:=K) (B:=σ) ht (by positivity) (by positivity)
    hc (le_of_eq (by ring))
  obtain ⟨V,hv,hv',hl,_⟩ := joint_rows ht hu hk hσ hσ hc hx hx hx' hx'
  obtain ⟨C,hC,_,hpaid⟩ := hw.2
  have hp := packing_nonneg κ
  have hx₀ : ∀ᵐ z ∂μ₀, CellDecay p (stripHeat flatLeg t*Q z*stripHeat flatLeg t) κ σ
      (fun l => V l z) := by
    simp_rw [flat_padded ht hr]
    exact hl
  intro i j
  obtain ⟨f,hi,he,hm⟩ := mean_waves (i:=i) (j:=j) ht hu hk hσ
    (by positivity : 0 < 1+packing κ*(K+K)) hv hv' hx₀
  refine ⟨f,hi,he.trans (le_trans ?_ (hpaid hc hσ hK)),hm⟩
  have hs : 0 ≤ shellFactor κ := by
    have hh₁ := packing_nonneg (κ/2)
    have hh₂ := packing_nonneg (κ/2/2)
    unfold shellFactor
    positivity
  unfold rowEnergy
  apply le_mul_of_one_le_left (by positivity)
  linarith only [hC]


theorem mean_rows (b : Seed.Cover w) (hw : 0 < w) (hk : 0 < κ)
    (ha : 0 ≤ A) (hs : StronglyMeasurable Q)
    (h : ∀ x y, Bound μ₀ 4 (fun v => physicalHeatSmoothedKernel hr (Q v) (x,y))
      (A/blockScale w*Real.exp (-(2*κ)*(dist x y/w)))) :
    MeanRows b hr Q P (Real.exp (4*κ)*A) κ := by
  intro i j
  suffices hh : PointFourth μ₀ hr Q (b.center i) (b.center j) w
      (rowPrice b i j κ (Real.exp (4*κ)*A)/blockScale w) from hh.box hs
  intro p q hp hq
  have hd : dist (b.center i) (b.center j)/w ≤ dist p q/w+2 := by
    rw [div_le_iff₀ hw,add_mul,div_mul_cancel₀ _ hw.ne']
    linarith only [dist_triangle (b.center i) p (b.center j),dist_triangle p q (b.center j),
      dist_comm p (b.center i),hp,hq]
  refine (h p q).mono ?_
  have he : Real.exp (-(2*κ)*(dist p q/w)) ≤ Real.exp (4*κ) *
      Real.exp (-(2*κ)*(dist (b.center i) (b.center j)/w)) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hd hk.le]
  exact (mul_le_mul_of_nonneg_left he (show 0 ≤ A/blockScale w by unfold blockScale; positivity)).trans_eq
    (by unfold rowPrice; ring)

end Critical.LinearFlow.Meter
