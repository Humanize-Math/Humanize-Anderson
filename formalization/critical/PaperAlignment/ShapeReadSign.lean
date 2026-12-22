import PaperAlignment.ShapeReadMotion
import PaperAlignment.ShapeChordBorn

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance segRealMoment : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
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
open Tangent Gauge.Shot
open Outer.Residual
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "s₀" => (F.pinned r₀)
variable {y l R L K C J M τ σ ρ κ : ℝ} {E : Set (ℕ → Ω)}
  {x x' : UnitTorus} {f g : H}

open Tangent.Match Tangent.Radii Tangent.Origin TwoLoop.Physical
open Gauge.Room Outer.Modulation Alarm.OffBall.Collar Outer
local notation "ν₁" => Seed.product P


local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1
variable (h : (F.pinned r₀).Room w)


open scoped ComplexConjugate
variable (p : (F.pinned r₀).Shot y)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => F.grid.firstFace y

theorem real_moment (hw : ∀ᶠ u in 𝓝 w, (s₀).Room u) {D : ℝ} (hd : D ≤ M)
    (hx : SquareBound (ν₀) (Trajectory.centeredRead (Seed.product P)
      ((h.safe (k₀)).indicator (fun z =>
        Outer.Residual.variation (c₀) (angularExcess h (k₀) z) z unitVector unitVector))) D) :
    modeCost (Seed.product P)
      ((h.safe (k₀)).indicator (fun z => (signedInsertion p h 0 z).re)) M := by
  let V := (h.safe (k₀)).indicator (fun z =>
    Outer.Residual.variation (c₀) (angularExcess h (k₀) z) z unitVector unitVector)
  obtain ⟨d⟩ := shapeDrive_exists hw (show (0:Input).1 = 0 from rfl) 1
  have he := d.physical_eq p.bound p.arc (h.safe_meas p.bound) (Set.Subset.refl _)
    unitVector unitVector
  have hm : AEStronglyMeasurable V ν₀ := (d.measured (h.readTape p.bound p.arc)
    (h.safe_meas p.bound) unitVector unitVector).aestronglyMeasurable.congr he
  have hc : MemLp (Trajectory.centeredRead (Seed.product P) V) 2 ν₀ :=
    (memLp_two_iff_integrable_sq_norm (hm.sub aestronglyMeasurable_const)).mpr hx.int
  have hv : Integrable V ν₀ := ((hc.integrable one_le_two).add
    (integrable_const (∫ z, V z ∂ν₀))).congr (.of_forall fun _ => sub_add_cancel _ _)
  have heq : (h.safe (k₀)).indicator (fun z => (signedInsertion p h 0 z).re) = fun z => (V z).re := by
    ext z
    unfold V
    by_cases hz : z ∈ h.safe (k₀)
    · have h₀ : (waveAt (c₀) z 0 : H) = Outer.Residual.state (c₀) z unitVector := by
        rw [wave_formula,Outer.Residual.state,liftOp,Contact.bare,ContinuousLinearMap.mul_apply,
          ContinuousLinearMap.neg_apply,map_neg,sub_eq_add_neg]
      rw [indicator_of_mem hz,indicator_of_mem hz,signedInsertion,angularExcess,h.chord_split,add_sub_cancel_left,h₀,Outer.Residual.variation,
        ← inner_conj_symm,Complex.conj_re]
    rw [indicator_of_not_mem hz,indicator_of_not_mem hz,Complex.zero_re]
  rw [heq]
  refine ⟨hv.re,hx.pos.trans hd,?_,?_⟩
  all_goals
    rw [show (∫ u, (V u).re ∂ν₀) = (∫ u, V u ∂ν₀).re from integral_re hv]
    have hb (z) : ‖(V z).re - (∫ u, V u ∂ν₀).re‖^2 ≤
        ‖Trajectory.centeredRead (Seed.product P) V z‖^2 := by
      rw [← Complex.sub_re,Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
    have hi : Integrable (fun z => ‖(V z).re - (∫ u, V u ∂ν₀).re‖^2) ν₀ := hx.int.mono'
      ((hv.re.sub (integrable_const ((∫ u, V u ∂ν₀).re))).aestronglyMeasurable.norm.pow 2)
      (.of_forall fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)];exact hb z)
  · exact hi
  · exact (integral_mono hi hx.int hb).trans (hx.bound.trans (pow_le_pow_left₀ hx.pos hd 2))

theorem signed_mode (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u) (p : Fit N A θ), w ∈ Plate β J A →
    let s := F.pinned r₀
    let h := hw.self_of_nhds
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-100*A) →
    modeCost (Seed.product P) ((h.safe j).indicator (fun z => (signedInsertion r h 0 z).re))
      (3*root N^(-200:ℤ)) := by
  obtain ⟨U,hU,h₀⟩ := angular_envelope W φ ψ m B J
  obtain ⟨D,hD⟩ := eventually_atTop.mp ((allowance_length q.beta).and
    ((allowance_poly q.beta  ((4*U+2)*(Real.exp 1)^2) 1).and
      (allowance_poly q.beta (fixedPrice q B) 1)))
  filter_upwards [shape_variance_velocity W φ ψ m hprof B J hu,h₀,eventually_ge_atTop D,
    shape_velocity_allowance W m B,short_exp (b:=1) zero_lt_one] with N hn hl hh ht hshort
  intro A θ F r₀ w hw p hp s h r σ j ha hs
  let b := h.contact r.bound r.arc
  obtain ⟨hx,hb,hr⟩ := hD _ (hh.trans p.low)
  rw [pow_one] at hb hr
  have hv : 0 < σ := p.pos (Nat.zero_le _)
  have heq : b.S = σ^2 := by
    change Real.exp (-(-Real.log σ))^2 = _
    rw [neg_neg,Real.exp_log hv]
  obtain ⟨Y,hm,hy,hu',hv'⟩ := hl h hp p
  have hsafe := h.safe_meas r.bound
  obtain ⟨S,hS,he,hp',h₁,h₂⟩ := angular_split h hsafe hs (p.positive.le.trans p.low)
    (by positivity) (h.cap_weight hp p hU hb) hm hy hu' hv'
  have h₃ := hn hw p hp ha hS he hp' 0 1 rfl h₁
  obtain ⟨d⟩ := shapeDrive_exists hw (show (0:Input).1 = 0 from rfl) 1
  let a := h.readTape r.bound r.arc
  have hi : j < s.grid.k := Shot.initial_index p hu s
  have he' : Real.exp (-100*A) ≤ root N^(-200:ℤ) := by
    refine le_trans (Real.exp_le_exp.mpr (by linarith only [s.pos] : -100*A ≤ -A)) ?_
    simpa using (hshort p.low).le
  refine real_moment h r hw (by linarith only [he'] :
    root N^(-200:ℤ)+2*Real.exp (-100*A) ≤ 3*root N^(-200:ℤ)) ?_
  refine adjoin_centered (d.measured a hS unitVector unitVector)
    (d.measured a hsafe unitVector unitVector)
    (d.physical_eq r.bound r.arc hS he _ _)
    (d.physical_eq r.bound r.arc hsafe (Set.Subset.refl _) _ _)
    h₃ (Real.exp_pos _).le ?_
  exact pay_angular_excess h 0 0 hw p r.bound r.arc heq (by linarith only [hu]) hx.big hr
    (ht s p j hi ((s.grid.onArc r.bound r.arc).before.trans_eq heq)) he h₂

end ShapeGauges
end Critical.Shield.Method.Vary
end
