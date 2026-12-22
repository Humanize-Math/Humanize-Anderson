import Critical.SpatialKernelModel
import Critical.SpatialMaskCount

/-! Localized envelopes for the exceptional kernel scales. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 105000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method Set
variable {x : UnitTorus} {E F : Set (Space Ω)}
  {T D b γ κ K c R : ℝ} {h : ℕ}



open Method.MeanPath

def elevated (a : Course (Space Ω) m) (l : ℕ) (s D d : ℝ)
    (x : UnitTorus) : Set (Space Ω) :=
  {z | ∃ y : Contact (Space Ω) β, Frozen a l s y ∧
    Peak (y.rawKernel (le_refl (1/4:ℝ)) z) x s D d}

def QuietPeaks (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (a : Course (Space Ω) m) (j : ℕ) (T D d κ : ℝ) :=
  ∀ i, a.τ ≤ quarterTime T i → let s := stepRadius T i
    ∀ x, Bounds Wn φ a x s κ κ (elevated a (lastAt a.r j (s^2)) s D d x)

theorem peak_packets (hA : 1 ≤ A) (hC : 0 < C) (hc : 0 < c)
    (hb : 0 < b) (hγ : 0 < γ) (hγ' : γ ≤ c/2) (hd : 0 < d) (hK : 0 < K) :
    ∃ D δ L : ℝ, 0 < D ∧ 0 < δ ∧
      ∀ {a : Course (Space Ω) m} {j : ℕ} {T κ : ℝ},
      (∀ i, a.τ ≤ quarterTime T i →
        Represented Wn φ a (lastAt a.r j (stepRadius T i ^ 2)) (stepRadius T i) A C c) →
      QuietPeaks Wn φ a j T D δ κ →
      Packets Wn φ a T L κ κ (highSlot a j T b γ d K) := by
  obtain ⟨D,d',hD,hd',hp⟩ := peak_constants hC hc hb hγ hγ' hd hK
  obtain ⟨r,_,hcost⟩ := small_tail hc (by positivity : 0 < d'/4) C
  let R := max A r
  have hcost' : C*Real.exp (-(c*R)) ≤ d'/4 := (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (le_max_right A r) hc.le)))
    hC.le).trans hcost
  refine ⟨D,d'/4,2*(R+D),hD,by positivity,?_⟩
  intro a j T κ hmodel hq x i hτ s
  by_cases hx : ∃ y, Frozen a (lastAt a.r j (s^2)) s y
  · obtain ⟨l,hl,hw,hpadding,Y,hY,hf,he⟩ := hmodel i hτ
    obtain ⟨E,hreads,hgets,hgives⟩ :=
      peak_cut hA hD (step_pos T i) hd' (le_max_left A r) hcost' hY hf hl hw hpadding
        x Wn (a := a)
    refine ⟨E,hreads,?_,?_⟩
    · intro U hU
      refine (measureReal_mono (Set.inter_subset_inter ?_ Set.Subset.rfl)).trans (hq i hτ x U hU)
      intro z hz
      obtain ⟨y,hy⟩ := hx
      exact ⟨y,hy,by rw [he y hy]; exact hgives z hz⟩
    intro y hy z h
    obtain ⟨_,w,u,hw,hu,hh⟩ := h
    unfold LocalSlot at hh
    push_neg at hh
    obtain ⟨p,q,hpq⟩ := hh
    apply hgets
    rw [he w hw] at hpq
    refine hp (step_pos T i) (hY.size _) x u ?_ p q hpq
    rw [dist_comm] at hu
    exact (dist_triangle u y x).trans ((add_le_add hu hy).trans_eq (by ring))
  refine ⟨∅,.inl rfl,?_,?_⟩
  · intro U hU
    simp only [Set.empty_inter,measureReal_empty]
    positivity
  rintro y hy z ⟨_,w,u,hw,_⟩
  exact (hx ⟨w,hw⟩).elim
end Critical.Shield.Spatial
