import PaperAlignment.ShapeReadReady
import PaperAlignment.ShapeChordZones
import Critical.TangentThirdFixedColumns

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance instAlarmCubicBasicInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance instAlarmCubicBasicTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
open Outer.Modulation Shot
open Alarm.OffBall.Collar
variable (h : s.Room w)


local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

open TwoLoop.Return.FinitePart (segment)

theorem segment_body_velocity (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {A θ : ℝ} {s : Gauge W (segment φ ψ t₀ ht₀) m B A} {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (p : Fit N A θ), w ∈ Plate β J A →
    let h := hw.self_of_nhds
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    let b := h.contact r.bound r.arc
    h.Activation j (Real.exp (-β*A)) →
    ∀ {E : Set (ℕ → Ω)}, MeasurableSet E → E ⊆ h.safe j →
    (ν₀).real Eᶜ ≤ Real.exp (-64*A) →
    ∀ v : Input, (∀ᵐ z ∂(ν₀).restrict E, σ^2*h.weightAt v z ≤ allowance β A) →
    ∃ χ : I → I → (ℕ → Ω) → ℂ,
      (∀ a k, InFourth (Seed.product P) (χ a k)) ∧
      (∀ a k, χ a k =ᵐ[ν₀] E.indicator
        (fun z => variation b (h.earlierJet j v z) z (e a) (e k))) ∧
      Tangent.Cubic.Price b.S (root N^(-240:ℤ)) (assembled (Seed.product P) b.field χ) := by
  obtain ⟨D,U,C,κ,hD,hU,hC,hκ,h₁⟩ := segment_read_ready W φ ψ m hprof B
  obtain ⟨U₀,h₀⟩ := eventually_atTop.mp (h₁.and ((fixed_limit q.beta
    (by linarith only [hu] : β ≤ 1) hκ (abs_nonneg _) hC hU.le (B:=replayCost q 2 B)).and
    ((rare_count q.beta q.setup.loss.K).and ((allowance_length q.beta).and
      (small_sections q.setup.beta)))))
  filter_upwards [eventually_ge_atTop U₀,grows.eventually (eventually_ge_atTop (1600:ℝ)),
    grows.eventually (eventually_ge_atTop (Real.exp 1 ^ 2)),
    grows.eventually (eventually_ge_atTop (2*|J|)),
    grows.eventually (eventually_ge_atTop (liftFactor q B)),
    eventually_ge_atTop (4:ℝ),eventually_ge_atTop (startFactor B),
    eventually_ge_atTop m.dependency,eventually_ge_atTop (2*max (max φ.radius ψ.radius) 2),
    eventually_ge_atTop D,third_rate q.beta,shape_velocity_allowance W m B] with N hn hx hx' hj hf h₄ h₅ h₆ h₇ hD' hl ht
  intro t₀ htₛ A θ s w hw p hp h r σ j b ha E hE he hm v hv
  have hs : 0 < σ := p.pos (Nat.zero_le _)
  have heq : b.S = σ^2 := by
    change Real.exp (-(-Real.log σ))^2 = _
    rw [neg_neg,Real.exp_log hs]
  have hi : j < s.grid.k := Shot.initial_index p hu s
  obtain ⟨hε,hε',-⟩ := h.plate_physical hp p hx hx' hj hf heq
  have hσ : Real.sqrt b.S = σ := heq ▸ Real.sqrt_sq hs.le
  have ht₀ : s.grid.t j ≤ σ^2 := (s.grid.onArc r.bound r.arc).before.trans_eq heq
  obtain ⟨hc,hd,hr,hx₀,he'⟩ := h₀ A (hn.trans p.low)
  have hfr : Frame (h.readTape hi.le r.arc) σ (replayCost q 2 B*A) C κ := by
    rw [← hσ]
    exact (hc htₛ h hp.1 hi r.arc hε hε').2.1
  have hu₀ : σ ≤ 1 := hσ ▸ (he' _ (s.grid.onArc r.bound r.arc).short).1
  have hA := h₄.trans p.low
  have hAp := s.pos
  have h₂ : A ≤ A^2 := by nlinarith only [hA]
  have hhh : 8 ≤ A^2 := by nlinarith only [hA]
  have h₈ : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (show 1 ≤ ⌊A⌋₊ from Nat.le_floor (by push_cast;linarith only [hA]))
  have hσ₀ : Real.exp (-(A+1)) ≤ σ := by
    refine le_trans ?_ (show h.data.i.ε ≤ σ from
      le_of_sq_le_sq (hε.trans_eq heq) hs.le)
    rw [data,record_scale,Real.exp_le_exp]
    linarith only [hA,(Plate.limits hp s.pos.le).2]
  let X := allowance β A
  have hX : 0 < X := hx₀.pos
  obtain ⟨d⟩ := drive_exists hw v
  have hh := ht s p j hi ht₀
  have hJ : ∀ᵐ z ∂(ν₀).restrict E,
      2*(1+amplification m)^j*(σ^2*h.weightAt v z) ≤ X^4 := by
    filter_upwards [hv] with z hz
    have hg : 0 ≤ h.weightAt v z := (norm_nonneg _).trans (le_max_right _ _)
    refine (mul_le_mul (mul_le_mul hx₀.big hh
      (pow_nonneg (by have := amplification_nonneg m;positivity) _) hX.le) hz
      (by positivity) (by positivity)).trans ?_
    rw [← sq,← pow_succ]
    exact pow_le_pow_right₀ hx₀.unit (by decide)
  have hthin := d.thin_velocity hw hi r.arc hE he hfr hu₀ hhh
    (Real.exp_pos _).le ha (by positivity : 0 < A^4) (radius_cover s p hA (h₅.trans p.low))
    (by positivity : 0 ≤ X^(-300:ℤ)) (hr ((Nat.cast_le.mpr hi.le).trans s.grid.count))
    (by positivity : 0 ≤ X^4) hJ
  have hrs : Responsive (h.readTape hi.le r.arc) σ U D κ := by
    rw [← hσ]
    exact (hc htₛ h hp.1 hi r.arc hε hε').2.2
  obtain ⟨χ,hχ,hχ',hq⟩ := d.third_total hw hi r.arc h₈ hE he (Real.exp_pos (-32*A))
    (by rw [← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*(-32*A) = -64*A by push_cast;ring];exact hm)
    (padded s hi (h₆.trans p.low) hs ht₀) hthin hε ((h₇.trans p.low).trans h₂)
    hU.le hD hκ.le ((hD'.trans p.low).trans h₂) hrs hX (hd hσ₀)
  exact ⟨χ,hχ,hχ',hq.weaken (hl p.low)⟩

end Room

open Room Shot TwoLoop.Return.FinitePart

theorem segment_body_columns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {A θ : ℝ} {s : Gauge W (segment φ ψ t₀ ht₀) m B A} {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (p : Fit N A θ), w ∈ Plate β J A →
    let h := hw.self_of_nhds
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-100*A) →
    let Z := fun v => Early h r.bound r.arc v (root N)
    Z (scalarMove σ) ∧ Z (noiseMove w) ∧
      ∀ u : MatrixData, ‖u‖ ≤ 1 → Z (kineticMove u) := by
  obtain ⟨U,hU⟩ := eventually_atTop.mp (allowance_length q.beta)
  obtain ⟨V,hV⟩ := eventually_atTop.mp
    ((allowance_poly q.beta (B*(Real.exp 1)^2) 1).and
    (allowance_poly q.beta ((q.setup.potential+1)*startFactor B) 1))
  filter_upwards [segment_body_velocity W φ ψ m hprof B J hu,eventually_ge_atTop U,
    eventually_ge_atTop V] with N hn hl hV'
  intro t₀ ht₀ A θ s w hw p hp h r σ j ha hs Z
  have hx := hU _ (hl.trans p.low)
  have hsafe := h.safe_meas r.bound
  obtain ⟨hm₀,hm₁⟩ := hV _ (hV'.trans p.low)
  rw [pow_one] at hm₀ hm₁
  obtain ⟨hz₁,hz₂,hz₃⟩ := h.basic_quiet hp p hx.unit hm₀ hm₁ r.bound
  have hc := hn ht₀ hw p hp ha hsafe (Set.Subset.refl _)
    (hs.trans (Real.exp_le_exp.mpr (by linarith only [s.pos] : -100*A ≤ -64*A)))
  have hq (v : Input) (hh : h.quiet σ j v) : Z v := by
    obtain ⟨χ,hχ,heq',hf⟩ := hc v hh
    refine ⟨χ,hχ,fun i k => ⟨fun _ => 0,integrable_const _,?_,?_⟩,hf⟩
    · rw [integral_zero]
      exact sq_nonneg _
    filter_upwards [heq' i k] with z hz
    simp only [hz,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),abs_zero,le_refl]
  exact ⟨hq _ hz₁,hq _ hz₂,fun u hu => hq _ (hz₃ u hu)⟩

end Gauge
end Critical.Shield.Method.Vary
end
