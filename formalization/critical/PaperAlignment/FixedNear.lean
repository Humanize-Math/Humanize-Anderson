import PaperAlignment.FixedMeasured

/-! A common charge estimate is stable on a neighborhood of the pair. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u : Input} {x₀ : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot (-N/100)) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime (-N/100)

variable {X : ℝ} (b : g.Large X N) (hx₀ : Allows β w x₀)
  {v : Input} {k : Grid 4} {F : (ℕ → Ω) → ℝ} {θ : ℝ}

local notation "Pair" => Input × State
local notation "j₀" => g.grid.firstFace (-N/100)
open Tangent
variable {x₁ : State}

variable (hmatrix : ∀ᶠ a : Pair in 𝓝 (w,x₀), Allows β a.1 a.2)
local notation "E₀" => h.safe j₀



private theorem pair_modes {Q : Grid 4 → Pair → Prop}
    (hs : ∀ k, lowProbe k → ∀ᶠ u in 𝓝 (w,x₀), Q k u) :
    ∀ᶠ u in 𝓝 (w,x₀), ∀ k, lowProbe k → Q k u := by
  have hp : ∀ᶠ u in 𝓝 (w,x₀), ∀ i j, Q (Difference.direction i j) u ∧
      Q (-Difference.direction i j) u :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (hs _ (.inr ⟨i,j,.inl rfl⟩)).and (hs _ (.inr ⟨i,j,.inr rfl⟩))
  filter_upwards [hp,hs _ (.inl rfl)] with u hu hz k hk
  rcases hk with rfl|⟨i,j,rfl|rfl⟩
  · exact hz
  · exact (hu i j).1
  exact (hu i j).2

private theorem pair_reserve {a b : ℝ} (hn : 100 ≤ N) (ha : N ≤ A)
    (hc : c ≤ 1/100) (h : |a| ≤ Real.exp (-(2*c*N))/2)
    (hd : |b-a| ≤ 6*Real.exp (-A/2)) :
    |b| ≤ Real.exp (-(2*c*N)) := by
  have ht : 12 ≤ Real.exp (-(2*c*N)- -A/2) := by
    linarith only [hn,ha,mul_le_mul_of_nonneg_right hc (by linarith only [hn] : 0 ≤ N),
      Real.add_one_le_exp (-(2*c*N)- -A/2)]
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at ht
  linarith only [ht,h,hd,abs_sub_abs_le_abs_sub b a]


include b hmatrix in
theorem ref_near (hn : 100 ≤ N) (ha : N ≤ A)
    (hc : c ≤ 1/100) (hy : 2*crudePrice m ≤ A)
    (hw : ∀ᶠ u in 𝓝 w, g.Room u) (hv : ‖v‖ ≤ Real.exp (8*A))
    (hs : (ν₀).real (E₀)ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (ht : p.AtReference h hx₀ v (Real.exp (-(2*c*N))/2)) :
    ∀ᶠ u : Pair in 𝓝 (w,x₀), ∀ {M X' : ℝ} {s : Gauge W φ m B M},
      A ≤ M → ⌊A⌋₊ = ⌊M⌋₊ → s.Large X' N → (∀ᶠ z in 𝓝 u.1, s.Room z) →
      ∀ p' : s.Shot (-N/100), ∀ h' : s.Room u.1,
        (ν₀).real (h'.safe (s.grid.firstFace (-N/100)))ᶜ ≤ Real.exp (-(crudePrice m+2)*M) →
        ∀ hx₁ : Allows β u.1 u.2,
        p'.AtReference h' hx₁ v (Real.exp (-(2*c*N))) := by
  have h₀ : 0 ≤ crudePrice m := by linarith only [crudePrice_ge m,abs_nonneg m.badRate]
  have hf := pair_modes (w:=w) (x₀:=x₀) (fun k hk =>
    (p.measured_ref_field h b hx₀ hmatrix ha hw hv hs k hk).near h₀ hy)
  have he := (p.measured_ref_mixed h b hx₀ hmatrix ha hw hv hs).near h₀ hy
  have hh : ∀ᶠ u : Pair in 𝓝 (w,x₀), ∀ᶠ t in 𝓝 u.1, g.Room t :=
    (continuous_fst.tendsto (w,x₀)).eventually (eventually_eventually_nhds.mpr hw)
  filter_upwards [hf,he,hh,eventually_eventually_nhds.mpr hmatrix] with u hu hu' hw₁ hm₁
  intro M X' s hm hf b' hw' p' h' hs' hx₁
  have hl := ha.trans hm
  have hr : M ≤ A+1 := by
    have hu := Nat.lt_floor_add_one M
    rw [← hf] at hu
    linarith only [hu,Nat.floor_le g.pos.le]
  have hv' := hv.trans (Real.exp_le_exp.mpr (by linarith only [hm] : 8*A ≤ 8*M))
  constructor
  · intro k hk
    exact pair_reserve hn ha hc (ht.field k hk)
      (hu k hk (p'.measured_ref_field h' b' hx₁ hm₁ hl hw' hv' hs' k hk) hm hr
        (p.same_pairSlope p' hf v k hw₁ hw'))
  exact pair_reserve hn ha hc ht.mixed
    (hu' (p'.measured_ref_mixed h' b' hx₁ hm₁ hl hw' hv' hs') hm hr
      (p.same_weightedSlope p' hf v hw₁ hw'))



end Shot
end Gauge
end Critical.Shield.Method.Vary
