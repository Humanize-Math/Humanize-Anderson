import PaperAlignment.ShapeAlarmCubicLocal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeAlarmCubicPrice : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance instShapeAlarmCubicPriceTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 725000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}
open Tangent
open Outer.Residual
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "s₀" => (F.pinned r₀)
variable {y l R L K C J M τ σ ρ κ : ℝ} {E : Set (ℕ → Ω)}
  {x x' : UnitTorus} {f g : H}

namespace ShapeDrive
variable (d : ShapeDrive F r₀ w v l)


open Alarm.OffBall.Collar
theorem price_shift (hj : j ≤ F.grid.k)
    (hy : y ∈ F.grid.arc j) (hA : 1 ≤ (⌊A⌋₊:ℝ))
    (hE : MeasurableSet E) (he : E ⊆ d.home.safe j)
    (ht : 0 ≤ τ) (hp : (ν₀).real Eᶜ ≤ τ^2)
    (hc : m.cost F.grid ⌊A⌋₊ j ≤ L*σ)
    (h : Thin (Seed.product P) (d.home.readTape hj hy) (d.primary j)
      (d.velocity j E) σ K C κ J L ρ)
    (hf : Probe σ x f) (hg : Probe σ x' g) (hx : dist x x' ≤ L*σ) :
    let a := d.home.readTape hj hy
    let V := Outer.Residual.entry a (d.primary j) (d.velocity j E) f g
    let S := d.sketch a x x' (L*σ) (σ^2*magnitude J K β) f g
    RMS (Seed.product P) (fun z => V z-S (d.localTrace j x (L*σ) z))
      (σ^2*priceRare J K C β κ L τ) := by
  intro a V S
  let R := L*σ
  have hs := h.frame.lower
  have hr := mul_le_mul_of_nonneg_right h.radius hs.le
  have hR : 0 < R := lt_of_lt_of_le (by positivity : 0 < 8*σ) hr
  have hq : 0 ≤ σ^2*magnitude J K β := mul_nonneg (sq_nonneg _) (magnitude_nn h.cost)
  refine h.frame.local_rare ((h.meas _ _).sub ((d.sketch_meas a x x' R _ f g).comp
    (d.localTrace_meas j x R))) h.cost hE.compl ht hp ?_ ?_
  · filter_upwards [h.size hf hg] with z hz
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hz (d.sketch_norm a x x' R hq f g _))
  have hl := d.local_recover hj hA
  filter_upwards [(ae_restrict_iff' (d.home.safe_meas hj)).mp hl,d.velocity_eq hj hE he,
    h.bound] with z hz hz' hu he'
  have hmem : z ∈ E := not_not.mp he'
  rw [indicator_of_mem hmem] at hz'
  let u := d.primary j z
  let t := d.localTrace j x R z
  let U := d.velocity j E z
  change m.cost F.grid ⌊A⌋₊ j ≤ R at hc
  have hv (l : H) (hi : Inside l x (10*R)) : a.b.V u l = a.b.V (t 0) l := by
    refine m.interior_action d.home.data.i F.grid B d.home.data.c d.home.data.kinetic
      d.home.symbol (s₀).rolling_good.2.1.1 j hA j ?_ l hi
    intro k v hv'
    exact Alarm.splice_inner hR (d.trace j z 0) k v
      (Metric.closedBall_subset_closedBall (by linarith only [hc,hR] :
        10*R + m.cost F.grid ⌊A⌋₊ j ≤ 12*R) hv')
  have hd : d.derivative t (localState a (t 0) x' R g) = U (localState a (t 0) x' R g) := by
    refine (hz (he hmem) x R hR hc _ (inside_expand (localState_inside (t 0) hg hr hs)
      (by change dist x x' + R/4 ≤ 10*R; change dist x x' ≤ R at hx; linarith only [hR,hx]))).trans ?_
    exact congrArg (fun M : Op => M (localState a (t 0) x' R g)) hz'.symm
  have hS : S t = stencil a U (t 0) x x' R f g := by
    unfold S sketch
    dsimp only
    rw [hd]
    exact if_pos (h.frame.stencil_size (R:=R) (t 0) hu hf hg)
  change ‖variation a U u f g-S t‖ ≤ _
  rw [hS]
  exact h.frame.variation_error u (t 0) hu hf hg hr
    (fun l h₀ => hv l (h₀.mono (by linarith only [hR])))
    (fun l h₀ => hv l (inside_expand h₀ (by change dist x x' ≤ R at hx; linarith only [hR,hx])))

open Outer.Start Outer.Modulation
variable {t U D M₀ : ℝ}

theorem independent_three (hj : j < F.grid.k) (hy : y ∈ F.grid.arc j)
    (hu : d.home.data.i.ε^2 ≤ RealAxis.HeatSymbol.time (-y)) (hr : 0 < R)
    (hd : (max (max φ.radius ψ.radius) 2 * Real.sqrt (RealAxis.HeatSymbol.time (-y))) ≤ R) :
    FixedIndep (Seed.product P) (fun x => d.localTrace j x R) R := by
  intro x y z hxy hxz
  exact Paths.patched_three W d.profile m F.grid d.index hj x y z
    (R:=12*R) (by positivity) hr (d.padding hj hy hu)
    (by linarith only [hr,hd,hxy]) (by linarith only [hr,hd,hxz])

theorem fixed_drive (hj : j ≤ F.grid.k)
    (hy : y ∈ F.grid.arc j) (hA : 1 ≤ (⌊A⌋₊:ℝ))
    (hE : MeasurableSet E) (he : E ⊆ d.home.safe j)
    (ht : 0 ≤ τ) (hp : (ν₀).real Eᶜ ≤ τ^2)
    (hc : m.cost F.grid ⌊A⌋₊ j ≤ L*σ)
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
    (d.price_shift hj hy hA hE he ht hp hc h hf hg hx).weaken hh⟩

theorem fixed_base (hj : j ≤ F.grid.k) (hy : y ∈ F.grid.arc j)
    (h : Frame (d.home.readTape hj hy) σ K C κ)
    (ha : 0 ≤ U) (hd : 8 ≤ D) (hk : 0 ≤ κ) (hl : D ≤ L)
    (hr : Responsive (d.home.readTape hj hy) σ U D κ)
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
      (Outer.Residual.fullPrice U K C β) D κ :=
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


open Tangent.Cubic (Price)
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

theorem third_total (hj : j < F.grid.k)
    (hy : y ∈ F.grid.arc j) (hA : 1 ≤ (⌊A⌋₊:ℝ))
    (hE : MeasurableSet E) (he : E ⊆ d.home.safe j)
    (ht : 0 < τ) (hp : (ν₀).real Eᶜ ≤ τ^2)
    (hc : m.cost F.grid ⌊A⌋₊ j ≤ L*σ)
    (h : Thin (Seed.product P) (d.home.readTape hj.le hy) (d.primary j)
      (d.velocity j E) σ K C κ J L ρ)
    (hu : d.home.data.i.ε^2 ≤ RealAxis.HeatSymbol.time (-y)) (hd : max (max φ.radius ψ.radius) 2 ≤ L)
    (hu' : 0 ≤ U) (hd' : 8 ≤ D) (hk : 0 ≤ κ) (hl : D ≤ L)
    (hr : Responsive (d.home.readTape hj.le hy) σ U D κ)
    (hM : 0 < M) (hb : Shot.FixedAllowance M U K C β κ J L ρ τ σ) :
    let b := d.home.contact hj.le hy
    ∃ χ : I → I → (ℕ → Ω) → ℂ,
      (∀ a k, InFourth (Seed.product P) (χ a k)) ∧
      (∀ a k, χ a k =ᵐ[ν₀] E.indicator
        (fun z => variation b (d.excess j z) z (e a) (e k))) ∧
      Price b.S (M^(-120:ℤ)) (assembled (Seed.product P) b.field χ) := by
  intro b
  have hs := h.frame.lower
  have hσ : Real.sqrt (RealAxis.HeatSymbol.time (-y)) = σ :=
    (congrArg Real.sqrt h.frame.time).trans (Real.sqrt_sq hs.le)
  have hh : (max (max φ.radius ψ.radius) 2 * Real.sqrt (RealAxis.HeatSymbol.time (-y))) ≤ L*σ := by
    rw [hσ]
    exact mul_le_mul_of_nonneg_right hd hs.le
  have hL : 0 < L := by linarith only [h.radius]
  have hi := d.independent_three hj hy hu (mul_pos hL hs) hh
  have hc' {x x' f g} (ff : Probe σ x f) (gg : Probe σ x' g) := d.fixed_drive hj.le hy hA hE he ht.le hp hc h
    (by positivity : 0 < M^20) hb.velocity hb.short ff gg
  have ha {x x' f g} (ff : Probe σ x f) (gg : Probe σ x' g) := d.fixed_base hj.le hy h.frame hu' hd' hk hl hr
    (by positivity : 0 < M^20) hb.field hb.patch ff gg
  obtain ⟨hg,hf⟩ := fixed_read (V:=b.field) (a₀:=d.home.readTape hj.le hy)
    (o:=d.primary j) (T:=d.velocity j E)
    (by positivity : 0 < M^20) (priceRare_nn (κ:=κ) (L:=L) h.frame h.cost h.ext)
    ht hs h.upper hL hi (fun ff gg => ⟨hc' ff gg,h.moment ff gg⟩) (fun ff gg => ha ff gg)
  refine ⟨_,hg,fun a k => d.physical_eq hj.le hy hE he (e a) (e k),?_⟩
  have heq : b.S = σ^2 := h.frame.time
  rw [heq]
  exact hf.weaken hb.total

end ShapeDrive
end ShapeGauges
end Critical.Shield.Method.Vary
end
