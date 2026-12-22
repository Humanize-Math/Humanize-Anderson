import Critical.SpatialKernelSlots
import Critical.JointHighMoving

/-! Compactness of both observation points and of the temperature
relative to the next mesh point. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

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



open Alarm.OffBall Alarm.OffBall.Source Method.MeanPath
variable {J : ℝ} {rates : Contact.Rates} {e : TailRange}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {α : ℕ → ℝ} {U Y : ℕ → Set (Space Ω)}
open Point.High
variable {z : ℕ → Space Ω} {r : Series v z} {f : EuclideanRealL2}

def NearSite (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (X : ℕ → UnitTorus) :=
  ∃ x : Coordinates 4, Tendsto (fun n =>
    dist (site (v n).radius (v n).site.z x) (X n)/(v n).radius) atTop (𝓝 0)

variable {X X' : ℕ → UnitTorus} {Y : ℕ → Contact (Space Ω) β} {ρ : ℕ → ℝ}

theorem NearSite.sub (h : NearSite v X) {l : ℕ → ℕ} (hl : StrictMono l) :
    NearSite (v ∘ l) (X ∘ l) :=
  let ⟨x,hx⟩ := h
  ⟨x,hx.comp hl.tendsto_atTop⟩

theorem near_site (h : ∀ n, dist (X n) (v n).site.z ≤ D*(v n).radius) :
    ∃ l : ℕ → ℕ, StrictMono l ∧ NearSite (v ∘ l) (X ∘ l) := by
  obtain ⟨l,x,hl,_,hx⟩ := lifts (fun n => (v n).radius_pos) (fun n => (v n).site.z) X
    (C := D) (.of_forall fun n => (div_le_iff₀ (v n).radius_pos).mpr
      ((dist_comm _ _).le.trans (h n)))
  exact ⟨l,hl,x,hx⟩

theorem moving_slots (hg : Matrices v) (hy : ∀ n, Frozen (v n).p (v n).j (ρ n) (Y n))
    (hs : ∀ n, 0 < ρ n) (hl : ∀ n, ρ n ≤ (v n).radius)
    (hu : ∀ n, (v n).radius ≤ 2*ρ n) :
    ∃ (l : ℕ → ℕ) (τ : ℝ), StrictMono l ∧ MovingSlots (v ∘ l) (ρ ∘ l) (Y ∘ l) τ := by
  have he n : (v n).radius ^ 2 = (v n).time := Real.sq_sqrt ((v n).p.r.pos _).le
  have h₁ n : (v n).time ≤ 4*(Y n).S := by
    rw [(hy n).time,← he,show (4:ℝ)=2^2 by norm_num,← mul_pow]
    exact pow_le_pow_left₀ (v n).radius_pos.le (hu n) _
  have h₂ n : (Y n).S ≤ (v n).time := by
    rw [(hy n).time,← he]
    exact pow_le_pow_left₀ (hs n).le (hl n) _
  have hh n : (Y n).S/(v n).time ∈ Set.Icc (1/4:ℝ) 1 := by
    have ht : 0 < (v n).time := (v n).p.r.pos _
    exact ⟨(le_div_iff₀ ht).mpr (by linarith only [h₁ n]),(div_le_one ht).mpr (h₂ n)⟩
  obtain ⟨u,hu,l,hl,hr⟩ := isCompact_Icc.tendsto_subseq hh
  refine ⟨l,u/4,hl,hg.sub hl,fun n => hy (l n),fun n => h₁ (l n),fun n => h₂ (l n),?_,?_⟩
  · linarith only [hu.1]
  · rw [show 4*(u/4)=u by ring]
    exact hr

theorem high_slots (hg : Matrices v) (hD : 0 < D)
    (hh : ∀ n, 0 < ρ n ∧ ρ n ≤ (v n).radius ∧ (v n).radius ≤ 2*ρ n ∧
      z n ∈ falsePeaks v ρ D d n) :
    ∃ (l : ℕ → ℕ) (τ : ℝ) (Y : ℕ → Contact (Space Ω) β) (X X' : ℕ → UnitTorus),
      StrictMono l ∧ MovingSlots (v ∘ l) (ρ ∘ l) Y τ ∧
      NearSite (v ∘ l) X ∧ NearSite (v ∘ l) X' ∧
      ∀ n, d < (Y n).S^2*‖(Y n).rawKernel (le_refl (1/4:ℝ)) (z (l n)) (X n,X' n)‖ := by
  have ha n : ∃ y : Contact (Space Ω) β, Frozen (v n).p (v n).j (ρ n) y ∧
      Peak (y.rawKernel (le_refl (1/4:ℝ)) (z n)) (v n).site.z (ρ n) (D+2) d :=
    (hh n).2.2.2
  choose Y hy hp using ha
  unfold Peak at hp
  choose X hx hx' hd using hp
  have h₀ n := mul_le_mul_of_nonneg_left (hh n).2.1 (by positivity : 0 ≤ D+2)
  obtain ⟨i,hi,hu⟩ := near_site (v := v) (X := fun n => (X n).1)
    (fun n => (hx n).le.trans (h₀ n))
  obtain ⟨j,hj,hv⟩ := near_site (v := v ∘ i) (X := fun n => (X (i n)).2)
    (fun n => (hx' (i n)).le.trans (h₀ (i n)))
  let f := i ∘ j
  have hf : StrictMono f := hi.comp hj
  obtain ⟨l,τ,hl,hm⟩ := moving_slots (ρ := ρ ∘ f) (Y := Y ∘ f) (hg.sub hf)
    (fun n => hy (f n)) (fun n => (hh (f n)).1) (fun n => (hh (f n)).2.1)
    (fun n => (hh (f n)).2.2.1)
  refine ⟨f ∘ l,τ,Y ∘ f ∘ l,fun n => (X (f (l n))).1,fun n => (X (f (l n))).2,
    hf.comp hl,hm,hu.sub (hj.comp hl),hv.sub hl,?_⟩
  intro n
  simp only [Function.comp_apply,(hy _).time,← pow_mul]
  exact hd _

end Critical.Shield.Spatial
