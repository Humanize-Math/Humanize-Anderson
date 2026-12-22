import Critical.ClockProfileOrigin
import Critical.ClockSingle

/-! A consecutive pair of stopped heat evolutions suffices for the
single-path condition, including the last, non-dyadic, scale. The
microscopic data use the actual variance, determinant and cutoff length. -/
noncomputable section
namespace Critical.Trajectory.Chart
open Modes Lifts Filter Topology TwoLoop
set_option maxHeartbeats 480000

def universalHeat : ℝ := 1/(16*Real.pi^2)

structure FinitePart (K : ℝ) where
  F : MatrixData → ℝ
  regular : DifferentiableOn ℝ F finiteCube
  bound : ∀ x ∈ finiteCube, ‖fderivWithin ℝ F finiteCube x‖ ≤ K

variable {K N C δ c : ℝ}

structure ClockProfile (q : Chart) (i : Cutoff) (x : ℝ) (l : ℕ)
    (C N K δ : ℝ) (f : FinitePart K) where
  flow : Profile.Schedule universalHeat C N K δ
  initial : Profile.Start flow (q.coefficientAt i x l) (q.cutoffAt i x l).length
    (q.varianceAt i x l) (q.coefficientAt i x l * f.F (entries (q.matrixAt i x l)))

variable {q : Chart} {i : Cutoff} {x : ℝ} {j l : ℕ} {f : FinitePart K}

namespace ClockProfile
variable (h : q.ClockProfile i x l C N K δ f)

def value := (h.flow.node h.flow.n).clock universalHeat
def time := h.flow.time h.flow.n

theorem anchored : q.Anchored i x l h.initial.point := ⟨rfl,rfl,rfl⟩

theorem finite : f.F (entries (q.matrixAt i x l)) = h.initial.point.A/h.initial.point.D := by
  change _ = q.coefficientAt i x l * _ / q.coefficientAt i x l
  exact (mul_div_cancel_left₀ _ h.initial.pos.ne').symm

end ClockProfile

def AdjacentProfiles (q : Chart) (i : Cutoff) (x : ℝ) (j : ℕ) (C K δ c : ℝ)
    (f : FinitePart K) : Prop :=
  ∃ (p : q.ClockProfile i x j C (scale j) K δ f)
    (r : q.ClockProfile i x (j+1) C (scale j) K δ f)
    (b : Partition K (scale j) δ c),
    p.time = r.time ∧ b.Readings (q.matrixAt i x j) (q.matrixAt i x (j+1)) p.value r.value

theorem AdjacentProfiles.adjacent (h : q.AdjacentProfiles i x j C K δ c f)
    (hl : C*(Real.log (scale j)+2) ≤ scale j*(scale j)^(-δ)) :
    q.Adjacent i x j K δ c := by
  obtain ⟨p,r,b,ht,hm⟩ := h
  exact ⟨p.initial.point,r.initial.point,b,p.anchored,r.anchored,p.initial.measured hl,
    r.initial.measured hl,ht,⟨f.F,f.regular,f.bound,p.finite,r.finite⟩,hm⟩

def ProfilePath (q : Chart) (u : ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ C K δ c : ℝ, 1 ≤ C ∧ 1 ≤ K ∧ 0 < δ ∧ δ < 1/4 ∧ 0 < c ∧
    ∃ f : FinitePart K,
      ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, ∀ a : ℝ, |a| ≤ R →
        let x := (q.plan i).base+i.width*a
        ∀ l, j ≤ l → l < i.last → q.AdjacentProfiles i x l C K δ c f

theorem ProfilePath.single {u : ℝ} (h : q.ProfilePath u) : q.SinglePath u := by
  intro R hR
  obtain ⟨C,K,δ,c,hC,hK,hδ,hu,hc,f,hr⟩ := h R hR
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.1 (scale_tendsto.eventually
    (Profile.log_eventually hC (show δ < 1 by linarith only [hu])))
  refine ⟨K,δ,c,hK,hδ,hu,hc,?_⟩
  filter_upwards [hr,eventually_ge_atTop j₀] with j hj hj'
  filter_upwards [hj] with i hi
  intro a ha _ l hl hv
  exact (hi a ha l hl hv).adjacent (hj₀ l (hj'.trans hl))

end Critical.Trajectory.Chart
