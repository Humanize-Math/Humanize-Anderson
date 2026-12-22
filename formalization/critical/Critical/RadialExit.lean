import Critical.RadialTrust

/-! Stop a physical course at its first cap crossing, retaining the final
post-insertion face if there is no crossing. All radial subruns can start
at arbitrary earlier radii, on either side of an insertion. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance radialExitFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}


local notation "μ₀" => (law P : Measure (Space Ω))


namespace MeanPath

variable {i j : ℕ} {x y A g : ℝ}



structure Stop (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (A : ℝ)
    (j : ℕ) (x : ℝ) : Prop where
  bound : j ≤ a.r.k
  inside : x ∈ a.r.arc j
  past : withinCap a P A j
  before : ∀ t ∈ a.r.arc j, t < x → |heightAt a P j t| < A
  exit : j < a.r.k → A ≤ |heightAt a P j x|

theorem stop_exists (hr : AdmissibleRecord W φ q m L B J a) (A : ℝ) :
    ∃ j x, Stop a P A j x := by
  by_cases hh : a.r.Reaches (heightAt a P) A
  · obtain ⟨j,x,h⟩ := hh.earliest (visible hr)
    exact ⟨j,x,h.stop,h.inside,h.earlier,h.current,fun _ => h.hit⟩
  have hb (j) (hj : j ≤ a.r.k) (t) (ht : t ∈ a.r.arc j) : |heightAt a P j t| < A :=
    lt_of_not_ge fun h => hh ⟨j,hj,t,ht,h⟩
  exact ⟨a.r.k,a.r.logPoint a.r.k,le_rfl,a.r.arc_left _,fun i hi => hb i hi.le,
    fun _ ht _ => hb _ le_rfl _ ht,fun h => (lt_irrefl _ h).elim⟩

theorem Stop.near (h : Stop a P A j x) (hc : ContinuousOn (heightAt a P j) (a.r.arc j))
    (h₀ : |heightAt a P 0 (a.r.logPoint 0)| < A)
    (hs : ∀ i, j = i+1 → a.r.StepBound (heightAt a P) i (g^2)) :
    nearCap a P A g j x := by
  refine ⟨h.past,h.before,?_⟩
  rcases le_total |heightAt a P j x| A with hu|hu
  · exact hu.trans (le_add_of_nonneg_right (sq_nonneg _))
  have he : a.r.Earliest (heightAt a P) A j x :=
    ⟨h.bound,h.inside,hu,h.past,h.before⟩
  exact he.height hc h₀ (sq_nonneg _) hs

def RadialBound (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (R A : ℝ) : Prop :=
  ∀ j x, Stop a P (A*a.i.variance) j x → priorSafe a P j ∧
    ∀ i ≤ j, ∀ y ∈ a.r.arc i, y ≤ x →
      Nonempty (Cap.Radial R a.i.variance (heightAt a P i y) (heightAt a P j x)
        (Real.exp (2*(x-y))))

theorem radial_bound (hl : 0 ≤ L+1) (hb : 0 < B) (d : Family m) (hh : 103 < m.H)
    (hk : 1 ≤ K) (hk' : 8*(10*q.setup.δ)*K < 1/100)
    (hT : TalentiSharpSobolev4) (h : PeelControl W φ q m L B J rates e)
    (hmean : PrefixMode W φ q m L B J K rates) :
    ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
      AdmissibleRecord W φ q m L B J a → ∀ R > 100*(radialPrice m P rates+1),
        RadialBound a P R (rates.height φ β J) := by
  have hs := stopped d.profiles d.moving h
  filter_upwards [hs,trusted hl hb d hh hk hk' hT h hmean,
    post_scalar W φ m (L+1) B d.profiles,eventually_ge_atTop (1:ℝ),
    Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (2*(φ.radius+3)))] with N hu ht he hn hv
  intro a ha hr R hR j x hx
  subst N
  have hp := ht a rfl hr j hx.bound hx.past
  have hc := hx.near (visible hr j hx.bound) (initial_below hr hv rates)
    (g := coupling a.i.strength a.i.ε) (by
      intro i hij
      subst j
      refine (he a rfl hr.origin i hx.bound hp).trans (le_trans ?_ (inv_le_pair hr.corridor))
      exact pow_le_of_le_one (inv_nonneg.mpr a.i.length_pos.le) (inv_le_one_of_one_le₀ hn)
        (by decide))
  have hz := hu a rfl hr j hx.bound x hx.inside hc hp
  refine ⟨hp,?_⟩
  intro i hi y hy hyx
  rw [height_eq,height_eq]
  exact hz.radial hR hi hy hyx

end MeanPath
end Critical.Shield.Method
