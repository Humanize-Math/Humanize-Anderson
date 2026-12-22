import PaperAlignment.ShapeReadReady
import Critical.OriginVelocityColumns

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance segVelPriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance segVelPriceTopology : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


theorem common_velocity_allowance (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B : ℝ) :
    ∀ᶠ N in atTop, ∀ {φ : UnitTorusMollifier} {A θ : ℝ} (s : Gauge W φ m B A), Fit N A θ →
    ∀ j < s.grid.k, s.grid.t j ≤ Tangent.Radii.radius N A θ 0 ^ 2 →
    (1+amplification m)^j ≤ allowance β A := by
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (1+amplification m)
    (lt_add_of_pos_right (1:ℝ) q.setup.ratio)
  obtain ⟨U,hU⟩ := eventually_atTop.1 (allowance_poly q.beta (startFactor B ^ d) d)
  filter_upwards [eventually_ge_atTop U] with N hn
  intro φ A θ s p j hj ht
  have hm := amplification_nonneg m
  have h₀ := q.setup.ratio
  have ht' : (1+q.setup.g)^j ≤ Tangent.Radii.radius N A θ 0 ^ 2 / s.startTime := by
    rw [le_div_iff₀ s.startTime_pos,mul_comm,← power_prefix s hj]
    exact ht
  refine (pow_le_pow_left₀ (by positivity) hd.le j).trans ?_
  rw [← pow_mul,mul_comm d j,pow_mul]
  exact (pow_le_pow_left₀ (by positivity) (ht'.trans (radius_ratio s p)) d).trans (by
    rw [mul_pow]
    exact hU A (hn.trans p.low))

theorem segment_price_uniform (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1),
    ∀ {A θ : ℝ} {s : Gauge W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A} {w : Input}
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
    let V := E.indicator (fun z => variation b (h.earlierJet j v z) z unitVector unitVector)
    SquareBound (ν₀) (Trajectory.centeredRead (Seed.product P) V) (root N^(-200:ℤ)) := by
  obtain ⟨D,U,C,κ,-,-,hC,hκ,h₁⟩ := segment_read_ready W φ ψ m hprof B
  obtain ⟨U₀,h₀⟩ := eventually_atTop.mp (h₁.and ((price_limit q.beta
    (by linarith only [hu] : β ≤ 1) hκ (abs_nonneg _) hC (B:=replayCost q 2 B)).and
    ((rare_count q.beta q.setup.loss.K).and ((allowance_length q.beta).and
      (small_sections q.setup.beta)))))
  filter_upwards [eventually_ge_atTop U₀,grows.eventually (eventually_ge_atTop (1600:ℝ)),
    grows.eventually (eventually_ge_atTop (Real.exp 1 ^ 2)),
    grows.eventually (eventually_ge_atTop (2*|J|)),
    grows.eventually (eventually_ge_atTop (liftFactor q B)),
    eventually_ge_atTop (4:ℝ),eventually_ge_atTop (startFactor B),
    eventually_ge_atTop m.dependency,eventually_ge_atTop (2*max (Critical.TwoLoop.Return.FinitePart.segment φ ψ 0 ⟨le_rfl,zero_le_one⟩).radius 2),
    length_rate q.beta,common_velocity_allowance W m B] with N hn hx hx' hj hf h₄ h₅ h₆ h₇ hl ht
  intro tₛ htₛ A θ s w hw p hp h r σ j b ha E hE he hm v hv V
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
  have hσ₀ : Real.exp (-2*A) ≤ σ := by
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
  have hn' := zero_lt_one.trans p.positive
  have hnx : 0 < root N := Real.rpow_pos_of_pos hn' _
  apply d.price_moment hw hi r.arc h₈ hE he (Real.exp_pos (-32*A)).le
    (by rw [← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*(-32*A) = -64*A by push_cast;ring];exact hm)
    (padded s hi (h₆.trans p.low) hs ht₀) hthin hε ((h₇.trans p.low).trans h₂) (by positivity)
  exact (hd hσ₀).trans (pow_le_pow_left₀ (by positivity) (hl p.low) 2)

end Room

open Room Shot

theorem segment_velocity_three (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1),
    ∀ {A θ : ℝ} {s : Gauge W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A} {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (p : Fit N A θ), w ∈ Plate β J A →
    let h := hw.self_of_nhds
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-100*A) →
    let Z := fun v => smallChange h j r.bound _ r.arc v N
    Z (scalarMove σ) ∧ Z (noiseMove w) ∧ ∀ u : MatrixData, ‖u‖ ≤ 1 → Z (kineticMove u) := by
  obtain ⟨U,hU⟩ := eventually_atTop.mp ((allowance_length q.beta).and
    ((allowance_poly q.beta (B*(Real.exp 1)^2) 1).and
    (allowance_poly q.beta ((q.setup.potential+1)*startFactor B) 1)))
  filter_upwards [segment_price_uniform W φ ψ m hprof B J hu,eventually_ge_atTop U] with N hn hl
  intro tₛ htₛ A θ s w hw p hp h r σ j ha hs Z
  obtain ⟨hx,hb,hr⟩ := hU _ (hl.trans p.low)
  rw [pow_one] at hb hr
  obtain ⟨h₁,h₂,h₃⟩ := h.basic_quiet hp p hx.unit hb hr r.bound
  have ht := hn htₛ hw p hp ha (h.safe_meas r.bound) (Set.Subset.refl _)
    (hs.trans (Real.exp_le_exp.mpr (by linarith only [s.pos] : -100*A ≤ -64*A)))
  exact ⟨ht _ h₁, ht _ h₂, fun u hu => ht _ (h₃ u hu)⟩

theorem segment_velocity_columns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1),
    ∀ {A θ : ℝ} {s : Gauge W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A} {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (p : Fit N A θ), w ∈ Plate β J A →
    let h := hw.self_of_nhds
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-100*A) →
    let Z := fun v => modeCost (Seed.product P) (r.velocityMode h v) (3*root N^(-200:ℤ))
    Z (scalarMove σ) ∧ Z (noiseMove w) ∧
      ∀ u : MatrixData, ‖u‖ ≤ 1 → Z (kineticMove u) := by
  filter_upwards [segment_velocity_three W φ ψ m hprof B J hu,
    short_exp (b:=1) zero_lt_one] with N hf hl
  intro tₛ htₛ A θ s w hw p hp h r σ j ha hs Z
  obtain ⟨h₁,h₂,h₃⟩ := hf htₛ hw p hp ha hs
  have he : Real.exp (-A) ≤ root N^(-200:ℤ) := by simpa using (hl p.low).le
  have hd : root N^(-200:ℤ) ≤ 3*root N^(-200:ℤ) := by linarith only [he,Real.exp_pos (-A)]
  exact ⟨r.velocity_mode h hw _ hd h₁,r.velocity_mode h hw _ hd h₂,
    fun u hu => r.velocity_mode h hw _ hd (h₃ u hu)⟩

end Gauge
end Critical.Shield.Method.Vary
