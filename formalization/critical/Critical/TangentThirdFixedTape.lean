import Critical.TangentThirdFixedRead

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovFixedTapeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovFixedTapeTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

namespace Drive
variable (d : Drive s w v)




open Outer.Start Outer.Modulation
variable {t U F M₀ : ℝ}

theorem independent_three (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j)
    (hu : d.home.data.i.ε^2 ≤ RealAxis.HeatSymbol.time (-y)) (hr : 0 < R)
    (hd : 2*(max φ.radius 2 * Real.sqrt (RealAxis.HeatSymbol.time (-y))) ≤ R) :
    FixedIndep (Seed.product P) (fun x => d.localTrace j x R) R := by
  intro x y z hxy hxz
  exact Paths.patched_three W (fun _ => φ) m s.grid d.index hj x y z
    (R:=12*R) (by positivity) hr (d.padding hj hy hu)
    (by linarith only [hr,hd,hxy]) (by linarith only [hr,hd,hxz])

theorem fixed_drive (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j ≤ s.grid.k)
    (hy : y ∈ s.grid.arc j) (hA : 1 ≤ (⌊A⌋₊:ℝ))
    (hE : MeasurableSet E) (he : E ⊆ d.home.safe j)
    (ht : 0 ≤ τ) (hp : (ν₀).real Eᶜ ≤ τ^2)
    (hc : m.cost s.grid ⌊A⌋₊ j ≤ L*σ)
    (h : Thin (Seed.product P) (d.home.readTape hj hy) (d.primary j)
      (d.velocity j E) σ K C κ J L ρ)
    (hm : 0 < M) (hu : magnitude J K β ≤ M)
    (hb : priceRare J K C β κ L τ ≤ M*t)
    (hf : Probe σ x f) (hg : Probe σ x' g) :
    let a := d.home.readTape hj hy
    let V := Outer.Residual.entry a (d.primary j) (d.velocity j E) f g
    FixedCell (Seed.product P) (fun x => d.localTrace j x (L*σ)) V x x'
      (σ^2*M) (L*σ) t := by
  intro a V
  have hs := h.frame.lower
  have hh : σ^2*priceRare J K C β κ L τ ≤ σ^2*M*t := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  refine ⟨by positivity,h.meas _ _,?_,fun hx => (h.far ht hf hg hx).weaken hh,fun hx => ?_⟩
  · filter_upwards [h.size hf hg] with z hz
    exact hz.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _))
  exact ⟨_,d.sketch_meas a x x' (L*σ) (σ^2*magnitude J K β) f g,
    (d.price_shift hw hj hy hA hE he ht hp hc h hf hg hx).weaken hh⟩

theorem fixed_base (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (h : Frame (d.home.readTape hj hy) σ K C κ)
    (ha : 0 ≤ U) (hd : 8 ≤ F) (hk : 0 ≤ κ) (hl : F ≤ L)
    (hr : Responsive (d.home.readTape hj hy) σ U F κ)
    (hm : 0 < M) (hu : 256*Slope.price K β ≤ M)
    (hb : Outer.Residual.fullPrice U K C β*Real.exp (-(κ*L)) ≤ M*t)
    (hf : Probe σ x f) (hg : Probe σ x' g) :
    let b := d.home.contact hj hy
    FixedCell (Seed.product P) (fun x => d.localTrace j x (L*σ))
      (slab b.field f g) x x' (σ^2*M) (L*σ) t := by
  intro b
  let a := d.home.readTape hj hy
  have hs := h.lower
  have ht : Measurable (d.primary j) := (measurable_pi_apply 0).comp (d.trace_meas j)
  have he (f g : H) (z : ℕ → Ω) : slab b.field f g z = exactPair a f g (d.primary j z) :=
    d.home.read_exact hj hy f g z
  have h₀ : Local (Seed.product P) (d.primary j) (slab b.field) σ
      (Outer.Residual.fullPrice U K C β) F κ :=
    h.localized ha hd hk hr ht he
  have hh : toll σ (Outer.Residual.fullPrice U K C β) κ (L*σ) ≤ σ^2*M*t := by
    rw [toll,mul_div_cancel_right₀ _ hs.ne',mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  have h₁ := mul_le_mul_of_nonneg_right hl hs.le
  refine ⟨by positivity,?_,?_,fun hx => (h₀.far hf hg h₁ hx).weaken hh,fun hx => ?_⟩
  · rw [funext (he f g)]
    exact (exact_meas a f g).comp ht
  · filter_upwards with z
    rw [he]
    have hn := Slope.field_size h (d.primary j z) g
    rw [h.time] at hn
    have hc : 0 ≤ Slope.price K β := by
      have := a.pos
      have := h.cost
      unfold Slope.price
      positivity
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right hf.size
      (norm_nonneg _)).trans ?_)
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left
      (hn.trans (mul_le_mul_of_nonneg_left hg.size hc)) (by norm_num : (0:ℝ) ≤ 16)).trans ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hu (sq_nonneg _))
  obtain ⟨X,hX,hv⟩ := h₀.short hf hg h₁ hx
  exact ⟨fun z => X (z 0),hX.comp (measurable_pi_apply 0),hv.weaken hh⟩

end Drive
end Gauge
end Critical.Shield.Method.Vary

