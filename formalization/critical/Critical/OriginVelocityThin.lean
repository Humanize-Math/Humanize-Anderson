import Critical.OriginVelocityActive

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovThinInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovThinTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} {f g : H}


namespace Room
open Outer.Modulation
variable (h : s.Room w)

theorem speed_bound (hw : ∀ᶠ u in 𝓝 w, s.Room u) (v : Input) (hj : j ≤ s.grid.k) :
    ∀ᵐ z ∂ν₀, h.good j z → ‖h.earlierJet j v z‖ ≤ 2*(1+amplification m)^j*h.weightAt v z := by
  let t (n : ℕ) := 1/((n:ℝ)+1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hu : Tendsto (fun n => w + t n • v) atTop (𝓝 w) :=
    by simpa using (ht.smul (tendsto_const_nhds (x := v))).const_add w
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hu.eventually hw)
  let θ (n : ℕ) := t (n+N)
  let a (n : ℕ) := w + θ n • v
  have ha (n : ℕ) : s.Room (a n) := hN _ (Nat.le_add_left N n)
  have hθ : Tendsto θ atTop (𝓝 0) := ht.comp (tendsto_add_atTop_nat N)
  have hn : ∀ᶠ n in atTop, θ n ≠ 0 := .of_forall fun n => by unfold θ t; positivity
  have ch : Chord θ a (fun _ => w) w v := Chord.directional _ hn hθ tendsto_const_nhds
  filter_upwards [h.raw_chord s.surface_coupled ha (fun _ => h) ch] with z hf
  intro hz
  let D := h.initialJet v s.surface z
  have cv := h.initial_chord ha (fun _ => h) ch hz.1 hf
  have cp : Chord θ (fun n => s.potentialAt 0 (a n) z) (fun _ => s.potentialAt 0 w z)
      (s.potentialAt 0 w z) D := by
    refine ⟨ch.ne,?_,tendsto_const_nhds,cv⟩
    have hh := (hθ.smul cv).add (tendsto_const_nhds (x := s.potentialAt 0 w z))
    rw [zero_smul,zero_add] at hh
    refine hh.congr' ?_
    filter_upwards [hn] with n hn'
    rw [smul_inv_smul₀ hn',sub_add_cancel]

  have hh : ‖h.jet v s.surface j z‖ ≤ (1+amplification m)^j*h.weightAt v z :=
    h.growth z ha (fun _ => h) ch cp hj hz.2
  have hd : 0 ≤ h.weightAt v z := (norm_nonneg _).trans (le_max_right _ _)
  have he : ‖h.initialJet v s.surface z‖ ≤ (1+amplification m)^j*h.weightAt v z :=
    (le_max_right _ _).trans (le_mul_of_one_le_left hd
      (one_le_pow₀ (le_add_of_nonneg_right (amplification_nonneg m))))
  have heq : h.earlierJet j v z = h.jet v s.surface j z - h.initialJet v s.surface z := by
    change _ = _ - h.jet v s.surface 0 z
    rw [h.split_derivative j,h.split_derivative 0]
    simp only [Room.earlierJet,Finset.range_zero,Finset.sum_empty]
    abel
  rw [heq,two_mul,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add hh he)

end Room

namespace Drive
variable (d : Drive s w v)

theorem thin_velocity (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j < s.grid.k)
    (hy : y ∈ s.grid.arc j)
    (hE : MeasurableSet E) (he : E ⊆ d.home.safe j)
    (h : Frame (d.home.readTape hj.le hy) σ K C κ)
    (hs : σ ≤ 1) (hl : 8 ≤ L) (hp : 0 ≤ τ) (ha : d.home.Activation j τ)
    (hM : 0 < M) (hc : L*σ/4 + 2*σ < M * Real.sqrt s.startTime)
    (hρ : 0 ≤ ρ) (hr : j*((2*M+1)^4*τ) ≤ ρ^2)
    (hJ : 0 ≤ J)
    (hn : ∀ᵐ z ∂(ν₀).restrict E,
      2*(1+amplification m)^j*(σ^2*d.home.weightAt v z) ≤ J) :
    Thin (Seed.product P) (d.home.readTape hj.le hy) (d.primary j)
      (d.velocity j E) σ K C κ J L ρ := by
  have ht : Real.sqrt (s.grid.t j) ≤ σ := Real.sqrt_le_iff.mpr ⟨h.lower.le,
    (s.grid.onArc hj.le hy).before.trans_eq h.time⟩
  have hh := d.velocity_eq hw hj.le hE he
  refine ⟨h,hs,hl,hJ,hρ,d.measured _ hE,?_,?_,?_⟩
  · filter_upwards [hh,d.home.speed_bound hw v hj.le,(ae_restrict_iff' hE).mp hn]
      with z hz hz' hd
    by_cases h₀ : z ∈ E
    · rw [hz,indicator_of_mem h₀]
      refine (mul_le_mul_of_nonneg_left (hz' (d.home.safe_good (he h₀))) (sq_nonneg _)).trans ?_
      exact le_trans (le_of_eq (by ring)) (hd h₀)
    rw [hz,indicator_of_not_mem h₀,norm_zero,mul_zero]
    exact hJ
  · filter_upwards [hh] with z hz
    by_cases h₀ : z ∈ E
    · rw [hz,indicator_of_mem h₀]
      exact d.home.travel_velocity v z hj.le ht
    rw [hz,indicator_of_not_mem h₀]
    intro x r f _
    rw [ContinuousLinearMap.zero_apply]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with y hy _
    exact hy
  intro x
  obtain ⟨S,hS,hp',h₀⟩ := d.home.sparse_velocity v hj.le ha hp hM hc ht x
  refine ⟨S,hS,hp'.trans hr,?_⟩
  filter_upwards [hh] with z hz hu f hf
  by_cases hk : z ∈ E
  · rw [hz,indicator_of_mem hk]
    exact h₀ z hu f hf
  rw [hz,indicator_of_not_mem hk,ContinuousLinearMap.zero_apply]

end Drive
end Gauge
end Critical.Shield.Method.Vary

