import Critical.OriginJetLipschitz

/-! A bound for the actual derivative after any number of layers.
It is the matrix component of the input velocity which incurs the
inverse microscopic time. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originJetGrowthInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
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


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P

theorem growth (z : ℕ → Ω) {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input} {D : Op}
    (ha : ∀ n, s.Room (a n)) (hb : ∀ n, s.Room (b n)) (ch : Chord θ a b w v)
    (cp : Chord θ (fun n => s.potentialAt 0 (a n) z) (fun n => s.potentialAt 0 (b n) z)
      (s.potentialAt 0 w z) D) (hj : j ≤ s.grid.k) (hs : ∀ i < j, h.Clean i z) :
    ‖h.velocity v z D j‖ ≤ (1+amplification m)^j * max (‖v.2.1.2.2‖*s.reserve) ‖D‖ := by
  let d (n : ℕ) := (a n).2.1.2.2-(b n).2.1.2.2
  let f (n l : ℕ) := s.potentialAt l (a n) z - s.potentialAt l (b n) z
  have hd : Tendsto (fun n => (θ n)⁻¹ • d n) atTop (𝓝 v.2.1.2.2) :=
    ch.vel.snd_nhds.fst_nhds.snd_nhds.snd_nhds
  have hv := velocity_chord h z ha hb ch cp hj hs
  have hm := (hd.norm.mul_const s.reserve).max cp.vel.norm
  refine le_of_tendsto_of_tendsto hv.vel.norm (hm.const_mul ((1+amplification m)^j)) ?_
  filter_upwards with n
  let η := max (‖d n‖*s.reserve) ‖f n 0‖
  have hx : dist (a n).2.1.2.2 (b n).2.1.2.2*s.reserve ≤ η := by
    rw [dist_eq_norm]; exact le_max_left _ _
  have ht : ‖(ha n).source.V (restore W z) - (hb n).source.V (restore W z)‖ ≤ η := by
    have hh : ‖f n 0‖ ≤ η := le_max_right _ _
    unfold f at hh
    rw [(ha n).potential,(hb n).potential] at hh
    exact hh
  have he := Directional.history_scaled (ha n) (hb n) z hj hx ht
  change ‖(θ n)⁻¹ • f n j‖ ≤ _ * max (‖(θ n)⁻¹ • d n‖*s.reserve) ‖(θ n)⁻¹ • f n 0‖
  have hq (u : Op) : ‖(θ n)⁻¹ • u‖ = ‖(θ n)⁻¹‖*‖u‖ := norm_smul _ u
  rw [hq,hq,norm_smul,mul_assoc ‖(θ n)⁻¹‖ ‖d n‖,← mul_max_of_nonneg _ _ (norm_nonneg _),
    mul_left_comm ((1+amplification m)^j)]
  exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

open Shot
theorem mass_start (σ : ℝ) (z : ℕ → Ω) (hz : h.Dry z)
    (t : ℝ) (g : s.Room (w + t • scalarMove σ)) :
    s.potentialAt 0 (w + t • scalarMove σ) z =
      s.potentialAt 0 w z + t • h.initialJet (scalarMove σ) s.surface z := by
  have he : g.data.i.ε = h.data.i.ε := by
    simp [data,record_scale,scalarMove]
  have hr : g.raw z = h.raw z := by
    simp only [raw,noise,he]
    simp [scalarMove]
  have hd : g.Dry z := by rwa [Dry,hr,he]
  have hh : h.rawJet (scalarMove σ) s.surface z = 0 := by simp [rawJet,scalarMove]
  rw [g.dry_value hd,h.dry_value hz,hr,bare,bare,initialJet,hh,sub_zero,
    ← map_smul,← map_add]
  congr 1
  change (w.2.1.1 + t * (1/σ^2) - 1) • (1:Field) - h.raw z =
    (w.2.1.1-1) • (1:Field) - h.raw z + t • ((1/σ^2) • (1:Field))
  rw [add_sub_right_comm,add_smul,smul_smul]
  abel

theorem scalar_growth (hw : ∀ᶠ u in 𝓝 w, s.Room u) (σ : ℝ) (z : ℕ → Ω)
    (hj : j ≤ s.grid.k) (hz : h.good j z) :
    ‖h.jet (scalarMove σ) s.surface j z‖ ≤ (1+amplification m)^j * (1/σ^2) := by
  let v := scalarMove σ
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
  let D := h.initialJet v s.surface z
  have cp : Chord θ (fun n => s.potentialAt 0 (a n) z) (fun _ => s.potentialAt 0 w z)
      (s.potentialAt 0 w z) D := by
    have hh : (fun n => s.potentialAt 0 (a n) z) = fun n => s.potentialAt 0 w z + θ n • D :=
      funext fun n => h.mass_start σ z hz.1 _ (ha n)
    rw [hh]
    exact Chord.directional _ hn hθ tendsto_const_nhds
  refine (h.growth z ha (fun _ => h) ch cp hj hz.2).trans
    (mul_le_mul_of_nonneg_left (max_le ?_ ?_) (pow_nonneg
      (add_nonneg zero_le_one (amplification_nonneg m)) _))
  · change ‖(0:Lifts.MatrixData)‖*s.reserve ≤ _
    rw [norm_zero,zero_mul]
    positivity
  have hh : D = ((1/σ^2:ℝ):ℂ) • (1:Op) := by
    simp only [D,initialJet,rawJet,v,scalarMove,zero_smul,zero_mul,map_zero,smul_zero,
      add_zero,sub_zero,multiplication_one]
  rw [hh]
  refine (norm_smul_le ((1/σ^2:ℝ):ℂ) (1:Op)).trans ?_
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le

end Room
end Gauge
end Critical.Shield.Method.Vary
