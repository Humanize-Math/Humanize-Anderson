import Critical.TangentThirdMesh
import PaperAlignment.ShapeReadWarm
import PaperAlignment.ShapeChordZones
import PaperAlignment.ShapeReadReady

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeAlarmCubicMesh : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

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


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual TwoLoop.Return Charge

open Paths Shot Outer.Residual.Touch

open Outer.Start Outer.Residual.ThirdLocal
open Shield.Alarm.OffBall.Collar


set_option maxHeartbeats 740000 in
theorem segment_third_mesh (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (η ξ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles) (B J : ℝ)
    (hu : β ≤ 1/100000000) :
    ∃ d k : ℝ, 0 < k ∧ ∀ᶠ N in atTop,
    ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0:ℝ) 1) {ψ : UnitTorusMollifier},
    ψ = η ∨ ψ = ξ ∨ ψ = Critical.TwoLoop.Return.FinitePart.segment η ξ t₀ ht₀ →
    let φ := Critical.TwoLoop.Return.FinitePart.segment η ξ t₀ ht₀
    ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
    w ∈ Plate β J A → ∀ p : Fit N A θ,
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    let a := h.contact r.bound r.arc
    let T := jointTape W φ ψ m s.grid h.data.i j
    let V := Seed.copy W 0
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-100*A) →
    ∃ Λ : (ℕ → Ω) → ℝ,
      ThirdSite (ν₁) T Λ a (root N) σ d (readRadius (root N)) k A h.data.c ∧
      Ordinary φ V h.data.i T Λ back a.S h.data.g σ (root N) A ∧
      Ordinary ψ V h.data.i T Λ front a.S h.data.g σ (root N) A ∧
      ThirdLocal.Clean φ V h.data.i a h.data.g h.data.c σ (root N) A := by
  obtain ⟨D,E,C,κ,hD,hE,hC,hκ,h₁⟩ := segment_read_ready W η ξ m hprof B
  obtain ⟨U,ρ,hU,hρ,h₂⟩ := rapid_free (Ω := ℕ → Ω) (δ := β)
  let d := max (D+16) (max (max (max η.radius ξ.radius) 2) (max (max η.radius ξ.radius) 2))
  have hd : 16 ≤ d := (by linarith only [hD] : 16 ≤ D+16).trans (le_max_left _ _)
  have hd' : D ≤ d := (by linarith : D ≤ D+16).trans (le_max_left _ _)
  have hd₀ : 0 < d := lt_of_lt_of_le (by norm_num) hd
  let k := min (κ/2) ρ
  have hk : 0 < k := lt_min (half_pos hκ) hρ
  let B₀ := replayCost q 2 B
  have hb : 0 ≤ B₀ := abs_nonneg _

  obtain ⟨Z,hZ,h₃⟩ := shape_zone_uniform W m B hu
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp (h₁.and (small_sections q.setup.beta))
  refine ⟨d,k,hk,?_⟩
  filter_upwards [h₃,clean_fee q.beta,grows.eventually (far hk),
    grows.eventually (segment_warmup η ξ (Seed.copy W 0) hd hk (by positivity : 0 ≤ U+2)),
    grows.eventually (eventually_ge_atTop (Residual.fullPrice E B₀ C β)),
    grows.eventually (eventually_ge_atTop (beamPrice E B₀ C β)),
    grows.eventually (eventually_ge_atTop (1600:ℝ)),
    grows.eventually (eventually_ge_atTop (Real.exp 1 ^ 2)),
    grows.eventually (eventually_ge_atTop (2*|J|)),
    grows.eventually (eventually_ge_atTop (liftFactor q B)),
    eventually_ge_atTop N₀,eventually_ge_atTop d,eventually_ge_atTop (16416:ℝ),
    eventually_ge_atTop (2*(max η.radius ξ.radius+3))]
      with N hz hz' hf' ht hp' hg' hx hx' hJ hp hN hdA h₆ hφ
  intro t₀ ht₀ ψ hψs φ A θ s w h hplate p r σ j a T V hact hsafe
  have hψ₀ : ψ.radius ≤ max η.radius ξ.radius := by
    rcases hψs with ez | ez | ez <;> rw [ez]
    · exact le_max_left _ _
    · exact le_max_right _ _
    · exact le_rfl
  have hψ : 2*(ψ.radius+3) ≤ N := by linarith only [hφ,hψ₀]
  have hw : 0 < σ := p.pos (Nat.zero_le _)
  have he : a.S=σ^2 := by
    change Real.exp (-(-Real.log σ))^2 = _
    rw [neg_neg,Real.exp_log hw]
  have hj : j < s.grid.k := Shot.initial_index p hu s
  have hy : Real.log σ ∈ s.grid.arc j := r.arc
  obtain ⟨hA,hA'⟩ := Plate.limits hplate s.pos.le
  obtain ⟨-,hhi,-⟩ := h.plate_strength hplate p
  obtain ⟨hl,hu',hv,ht',hg,hm⟩ := h.plate_physical hplate p hx hx' hJ hp he
  obtain ⟨hsmall,hmass⟩ := h.plate_weak hj hy hv hm
  obtain ⟨hn,hn'⟩ := h₀ A (hN.trans p.low)
  have he' : Real.sqrt (time (-(Real.log σ))) = σ := (congrArg Real.sqrt he).trans (Real.sqrt_sq hw.le)
  have hw₀ := hn' (time (-(Real.log σ))) (s.grid.onArc hj.le hy).short
  rw [he'] at hw₀
  obtain ⟨hw',hπ⟩ := hw₀
  have hh₀ := hn ht₀ h hA hj hy hl hu'
  dsimp only at hh₀
  rw [he'] at hh₀
  obtain ⟨-,hf,ha⟩ := hh₀
  have hu₀ := (Residual.contract a h.cube rfl).2
  have hK₀ : Residual.Rapid (a.a.shortGreen a.s) σ U ρ :=
    h₂ hw hw' hπ h.cube a rfl he
  have hK₁ : Residual.Rapid (a.a.shortGreen a.s) σ (U+2) k :=
    rapid_slow hK₀ he hw hU hu₀ hk (min_le_right _ _)
  have h₅ := p.positive.le.trans p.low
  obtain ⟨hs₀,hs₁⟩ := span_control hg.big p
  have hs : ThreeTape (Seed.product P) T (d*σ) := by
    rw [← he']
    exact joint_three W φ ψ m s.grid h.data.i hj
      ((h.touch_padding φ hj hy hl).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (Real.sqrt_nonneg _)))
      ((h.touch_padding ψ hj hy hl).trans (mul_le_mul_of_nonneg_right
        ((max_le_max_right (2:ℝ) hψ₀).trans ((le_max_left _ _).trans (le_max_right _ _))) (Real.sqrt_nonneg _)))
  have hi := h.data.i.length_pos
  have he₀ : h.data.i.length = -w.1 := h.data.size.length
  have ha₁ : 1 ≤ h.data.i.length := (h₅.trans hA).trans_eq he₀.symm
  have ha₂ : 16416 ≤ Real.exp h.data.i.length := by
    linarith only [h₆,p.low,hA,he₀,Real.add_one_le_exp h.data.i.length]
  have hg₀ : h.data.g*Real.sqrt h.data.i.length ≤ 16 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt hi.le,he₀]
    have hn₀ := zero_lt_one.trans_le h₅
    linarith only [(le_div_iff₀ hn₀).mp hhi,mul_le_mul_of_nonneg_left (show -w.1 ≤ 2*A by linarith only [hA',h₅]) (sq_nonneg h.data.g)]
  have hyy (z) : back (T z) 0 = φ.sample V h.data.i.ε z := by
    unfold T
    rw [back_joint]
    exact restore_field W φ h.data.i z
  have hxx (z) : front (T z) 0 = ψ.sample V h.data.i.ε z := by
    unfold T
    rw [front_joint]
    exact restore_field W ψ h.data.i z
  rw [he] at ht'
  obtain ⟨Λ,hb₀,hφ',hψ'⟩ := ht ht₀ hψs T ha₁ ha₂ (point_clear φ ((hφ.trans p.low).trans hA) h.data)
    (point_clear ψ ((hψ.trans p.low).trans hA) h.data) h.data.g_positive hg₀ hw hw' he ht'
    hg hs₁ (joint_meas W φ ψ m s.grid h.data.i j) hs hyy hxx hu₀ hK₁
  obtain ⟨hfees,hbeam⟩ := radius_guide hE.le hb hC q.beta h₅ hs₁ hp' hg'
  refine ⟨Λ,ThirdSite.build hb₀ hsmall hmass (hdA.trans p.low) (hf' A hs₀)
    hd hd' hf hE.le (min_le_left _ _) ha hfees hbeam ?_ ?_,hφ',hψ',
    (hz h p hact).clean hu hsafe hw h₅ (hz' p.low)⟩
  · intro f g z
    unfold T
    rw [back_joint]
    exact h.read_exact hj.le hy f g z
  · intro z
    unfold T
    rw [back_joint]
    exact h.bright_eq hj.le hy z

end Room
end Gauge
end Critical.Shield.Method.Vary
