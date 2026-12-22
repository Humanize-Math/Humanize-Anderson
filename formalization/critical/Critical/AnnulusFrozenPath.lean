import Critical.AnnulusFrozenRelative
import Critical.AnnulusFrozenChoice
import Critical.RadialTests

noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance annulusFrozenPathInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}

open VaryMatrix Topology
variable {L : Set ℝ} (p : VaryMatrix.Path L) (hd : 0 < δ) (hu : δ ≤ 1/8)
  {b : ℝ → Sample Z} (z : Z)
  (he : ∀ x ∈ L, (b x).ref.D = (p.ref x).D)
  (hc : ContinuousOn (fun x => (b x).V z) L)
  (hg : ∀ x ∈ L, Screen.Lower (p.symbol x) (Screen.form ((b x).A z)) t δ)

include he hc hg in
theorem path_control (ht : 0 < t) {y : ℝ} (hy : y ∈ L) :
    ∀ᶠ x in 𝓝[L] y, ∀ (r : ℝ) (u : UnitTorus),
      |Screen.rayleigh (pick hd hu (p.symbol x)) (Screen.form ((b x).A z)) t (testing r u) -
        Screen.rayleigh (pick hd hu (p.symbol y)) (Screen.form ((b y).A z)) t (testing r u)| ≤
        7 * p.cost z b t δ x y *
          |Screen.rayleigh (pick hd hu (p.symbol y)) (Screen.form ((b y).A z)) t (testing r u)| ∧
      ∀ (S : Set UnitTorus) (f : UnitTorusL2),
      |Local.reading (pick hd hu (p.symbol x)) ((b x).A z) t S f -
        Local.reading (pick hd hu (p.symbol y)) ((b y).A z) t S f| ≤
          7 * p.cost z b t δ x y*(‖f+f‖^2/δ) := by
  have hh : ∀ᶠ x in 𝓝[L] y, ‖(b x).V z‖ ≤ ‖(b y).V z‖+1 :=
    (hc.norm y hy).tendsto.eventually (ge_mem_nhds (lt_add_one _))
  filter_upwards [hh,self_mem_nhdsWithin] with x hx hx'
  intro r u
  let ε := p.difference x y + ‖(b x).V z - (b y).V z‖
  have hv : ‖(b x).V z - (b y).V z‖ ≤ ε := le_add_of_nonneg_left (p.diff_nn _ _)
  have hε := (norm_nonneg _).trans hv
  have hm (i j) : |p.G x i j - p.G y i j| ≤ ε :=
    (p.diff_le x y i j).trans (le_add_of_nonneg_right (norm_nonneg _))
  have hs : 0 ≤ 7 * p.cost z b t δ x y :=
    mul_nonneg (by norm_num) (mul_nonneg hε (by unfold budget; positivity))
  exact pair (Frozen.compare hd hu ht (p.cube x) (p.cube y) (he _ hx') (he _ hy)
    (hg _ hy) hε hm hv (le_add_of_nonneg_right zero_le_one))
    (Frozen.compare hd hu ht (p.cube y) (p.cube x) (he _ hy) (he _ hx') (hg _ hx')
      hε (fun i j => by rw [abs_sub_comm]; exact hm _ _) (by rw [norm_sub_rev]; exact hv) hx)
    ht hd hs ((above hd hu _).lower ht (hg _ hx')) ((above hd hu _).lower ht (hg _ hy)) r u



include he hc hg in
theorem path_cont (v : Probes) (ht : 0 < t) (r R H d : ℝ) (u : UnitTorus) :
    ContinuousOn (fun x => (v.choice (b x) (pick hd hu (p.symbol x)) ht r R H d).F z u) L := by
  have hf : ContinuousOn (fun x => v.run (b x) (pick hd hu (p.symbol x)) t R z u) L := by
    apply score_smooth.continuous.comp_continuousOn
    refine continuousOn_pi.mpr fun i y hy => p.from_cost (t := t) (δ := δ) z hc hy (7*(‖v.p i u+v.p i u‖^2/δ)) ?_
    filter_upwards [path_control p hd hu z he hc hg ht hy] with x hx
    exact ((hx r u).2 _ _).trans_eq (by ring)
  have hr : ContinuousOn (fun x =>
      Screen.rayleigh (pick hd hu (p.symbol x)) (Screen.form ((b x).A z)) t (testing r u)) L := by
    intro y hy
    refine p.from_cost (t := t) (δ := δ) z hc hy
      (7*|Screen.rayleigh (pick hd hu (p.symbol y)) (Screen.form ((b y).A z)) t (testing r u)|) ?_
    filter_upwards [path_control p hd hu z he hc hg ht hy] with x hx
    exact (hx r u).1.trans_eq (by ring)
  have h₁ := (first_smooth H).continuous.comp_continuousOn hf
  have h₂ := (second_smooth d).continuous.comp_continuousOn hr
  exact h₁.add ((continuousOn_const.sub h₁).mul h₂)



include he hc hg in
theorem guarded_cont (v : Probes) (ht : 0 < t) (r R H : ℝ) (u : UnitTorus) :
    ContinuousOn (fun x => (guarded v (b x) (p.symbol x)
      (pick hd hu (p.symbol x)) ht r R H δ).F z u) L := by
  refine (path_cont p hd hu z he hc hg v ht r R H δ u).congr ?_
  intro x hx
  exact congrFun (guarded_eq v (b x) ht r R H (above hd hu _) hd z (hg x hx)) u

end Critical.Shield.Frozen

