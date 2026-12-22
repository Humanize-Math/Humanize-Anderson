import Critical.SpatialMaskPackets
import Critical.SpatialTotalMaskTrial

noncomputable section
namespace Critical.Shield.Spatial.Deep
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialTotalMaskPacketsF : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialTotalMaskPacketsP : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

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



variable {ζ₀ : Depth}

def MaskBudget (ζ₀ : Depth) (a : Course (Space Ω) m) (K κ : ℝ) :=
  ∀ C X : ℝ, 0 ≤ C → C ≤ a.r.k*(2*(K+3)+1)^4 → 0 ≤ X →
    C*(Real.exp (-κ*a.i.length)*X + Real.exp (-(64*ζ₀.val)*a.i.length)) ≤
      Real.exp (-(κ/2)*a.i.length)*X + Real.exp (-(48*ζ₀.val)*a.i.length)

theorem mask_budget (q : Plan β) (K : ℝ) (hk : 0 < κ) :
    ∀ᶠ M in atTop, ∀ {m : Method q.setup} {a : Course (Space Ω) m},
      a.i.length = M → 0 ≤ a.N → a.N ≤ M → MaskBudget ζ₀ a K κ := by
  let D := |q.setup.loss.K| *(2*(K+3)+1)^4
  filter_upwards [Reset.eventually_poly (half_pos hk) 1 D,
    Reset.eventually_poly (by have := depth_pos ζ₀; positivity : (0:ℝ) < 16*ζ₀.val) 1 D] with M hm hn
  intro m a he hN hl C X _ hc hx
  have hh : C ≤ D*M := by
    refine hc.trans ((mul_le_mul_of_nonneg_right
      (a.r.count.trans (mul_le_mul (le_abs_self _) hl hN (abs_nonneg _)))
      (by positivity : 0 ≤ (2*(K+3)+1)^4)).trans_eq ?_)
    unfold D
    ring
  rw [he,mul_add,← mul_assoc]
  rw [pow_one] at hm hn
  refine add_le_add (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (hh.trans hm) (Real.exp_pos _).le).trans_eq ?_) hx)
      ((mul_le_mul_of_nonneg_right (hh.trans hn) (Real.exp_pos _).le).trans_eq ?_)
  all_goals rw [← Real.exp_add]; congr 1; ring

theorem mask_packets (hj : j ≤ a.r.k) (hK : 0 < K) (hd : 0 < D) (hk : 0 < κ)
    (hh : Sites Wn φ a D) (hq : QuietMasks ζ₀ Wn φ a j κ) (hu : MaskBudget ζ₀ a K κ)
    (T : ℝ) :
    Packets ζ₀ Wn φ a T ((D+K+3)*Real.sqrt K) (aperture κ) (κ/2) (flagged a Wn j T K) := by
  classical
  intro x i _ s
  let V := choices a j x s K
  choose! f hf hr hw using fun (v : Address a) (hv : v ∈ V) =>
    hh v.1 (((mem_choices v).mp hv).1.trans_le hj) v.2
  refine ⟨⋃ v ∈ V, f v,reads_union f V ?_,?_,?_⟩
  · intro v hv
    exact choices_read hK hd (step_pos T i) hv (hw _ hv)
  · intro A hA
    have hs : (⋃ v ∈ V, f v) ∩ A ⊆ ⋃ v ∈ V, (f v ∩ A) := by
      intro z hz
      obtain ⟨v,hv,he⟩ := mem_iUnion₂.mp hz.1
      exact mem_iUnion₂.mpr ⟨v,hv,he,hz.2⟩
    refine (measureReal_mono hs).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum (g := fun _ =>
      Real.exp (-κ*a.i.length)*(supply P).real A + Real.exp (-(64*ζ₀.val)*a.i.length)) ?_).trans ?_
    · intro v hv
      have ⟨hl,hs,_⟩ := (mem_choices v).mp hv
      exact (measureReal_mono (Set.inter_subset_inter (hr v hv) Set.Subset.rfl)).trans
        (hq v.1 hl v.2 x A (hA.mono (mul_le_mul_of_nonneg_left
          (Real.le_sqrt_of_sq_le hs) (aperture_pos hk).le)))
    rw [Finset.sum_const,nsmul_eq_mul]
    exact hu _ _ (by positivity) (choices_size hj hK x s) measureReal_nonneg
  intro y hy z hz
  obtain ⟨v,hv,he⟩ := choices_hit hK hy hz
  exact mem_iUnion₂.mpr ⟨v,hv,hf _ hv he⟩


end Critical.Shield.Spatial.Deep

