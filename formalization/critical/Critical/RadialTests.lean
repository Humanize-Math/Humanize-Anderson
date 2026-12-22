import Critical.RadialMatrix
import Critical.RadialComparison

/-! Continuity of the actual score and Rayleigh decisions, with a
moving principal matrix. No uniform bound on the family of probes
is needed for continuity at a given location. -/
noncomputable section
namespace Critical.Shield.VaryMatrix

open PAM4D FixedMass MeasureTheory Modes Readout Set Filter Topology Seed
open Alarm.Mass Trajectory.FirstContact
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 450000


namespace Path
variable {D : Set ℝ} (p : Path D) {t δ : ℝ} {Z : Type} [MeasurableSpace Z]
  {b : ℝ → Sample Z} (z : Z)
  (he : ∀ x ∈ D, (b x).ref.D = (p.ref x).D)
  (hc : ContinuousOn (fun x => (b x).V z) D)
  (hg : ∀ x ∈ D, Screen.Lower (p.symbol x) (Screen.form ((b x).A z)) t δ)

def cost (b : ℝ → Sample Z) (t δ x y : ℝ) :=
  (p.difference x y + ‖(b x).V z - (b y).V z‖)*budget t δ (‖(b y).V z‖+1)

include hc in
theorem cost_cont (y : ℝ) : ContinuousOn (fun x => p.cost z b t δ x y) D :=
  ((p.diff_cont y).add ((hc.sub continuousOn_const).norm)).mul continuousOn_const

include he hc hg in
theorem control (ht : 0 < t) (hd : 0 < δ) {y : ℝ} (hy : y ∈ D) :
    ∀ᶠ x in 𝓝[D] y, ∀ (r : ℝ) (u : UnitTorus),
      |Screen.rayleigh (p.symbol x) (Screen.form ((b x).A z)) t (testing r u) -
        Screen.rayleigh (p.symbol y) (Screen.form ((b y).A z)) t (testing r u)| ≤
        p.cost z b t δ x y *
          |Screen.rayleigh (p.symbol y) (Screen.form ((b y).A z)) t (testing r u)| ∧
      ∀ (S : Set UnitTorus) (f : UnitTorusL2),
      |Local.reading (p.symbol x) ((b x).A z) t S f -
        Local.reading (p.symbol y) ((b y).A z) t S f| ≤
          p.cost z b t δ x y*(‖f+f‖^2/δ) := by
  have hh : ∀ᶠ x in 𝓝[D] y, ‖(b x).V z‖ ≤ ‖(b y).V z‖+1 :=
    (hc.norm y hy).tendsto.eventually (ge_mem_nhds (lt_add_one _))
  filter_upwards [hh,self_mem_nhdsWithin] with x hx hx'
  intro r u
  let ε := p.difference x y + ‖(b x).V z - (b y).V z‖
  have hv : ‖(b x).V z - (b y).V z‖ ≤ ε := le_add_of_nonneg_left (p.diff_nn _ _)
  have hε := (norm_nonneg _).trans hv
  have hm (i j) : |p.G x i j - p.G y i j| ≤ ε :=
    (p.diff_le x y i j).trans (le_add_of_nonneg_right (norm_nonneg _))
  have hs : 0 ≤ p.cost z b t δ x y :=
    mul_nonneg hε (by unfold budget; positivity)
  exact pair (VaryMatrix.compare ht hd (p.cube x) (p.cube y) (he _ hx') (he _ hy)
    (hg _ hy) hε hm hv (le_add_of_nonneg_right zero_le_one))
    (VaryMatrix.compare ht hd (p.cube y) (p.cube x) (he _ hy) (he _ hx') (hg _ hx')
      hε (fun i j => by rw [abs_sub_comm]; exact hm _ _) (by rw [norm_sub_rev]; exact hv) hx)
    ht hd hs (hg _ hx') (hg _ hy) r u

include hc in
theorem from_cost {f : ℝ → ℝ} {y : ℝ} (hy : y ∈ D) (A : ℝ)
    (h : ∀ᶠ x in 𝓝[D] y, |f x-f y| ≤ p.cost z b t δ x y*A) :
    ContinuousWithinAt f D y := by
  have hh : ContinuousOn (fun x => p.cost z b t δ x y*A) D :=
    (p.cost_cont z hc _).mul continuousOn_const
  have ht := (hh y hy).tendsto
  rw [cost,p.diff_self,sub_self,norm_zero,add_zero,zero_mul,zero_mul] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [h] with x hx
  rwa [Real.norm_eq_abs]

include he hc hg in
theorem decide_cont (v : Probes) (ht : 0 < t) (r R H d : ℝ) (hd : 0 < δ) (u : UnitTorus) :
    ContinuousOn (fun x => (v.choice (b x) (p.symbol x) ht r R H d).F z u) D := by
  have hf : ContinuousOn (fun x => v.run (b x) (p.symbol x) t R z u) D := by
    apply score_smooth.continuous.comp_continuousOn
    refine continuousOn_pi.mpr fun i y hy => p.from_cost (t := t) (δ := δ) z hc hy (‖v.p i u+v.p i u‖^2/δ) ?_
    filter_upwards [p.control z he hc hg ht hd hy] with x hx
    exact (hx r u).2 _ _
  have hr : ContinuousOn (fun x =>
      Screen.rayleigh (p.symbol x) (Screen.form ((b x).A z)) t (testing r u)) D := by
    intro y hy
    refine p.from_cost (t := t) (δ := δ) z hc hy
      |Screen.rayleigh (p.symbol y) (Screen.form ((b y).A z)) t (testing r u)| ?_
    filter_upwards [p.control z he hc hg ht hd hy] with x hx
    exact (hx r u).1
  have h₁ := (first_smooth H).continuous.comp_continuousOn hf
  have h₂ := (second_smooth d).continuous.comp_continuousOn hr
  exact h₁.add ((continuousOn_const.sub h₁).mul h₂)

end Path

end Critical.Shield.VaryMatrix
