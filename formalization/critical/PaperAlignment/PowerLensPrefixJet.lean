import PaperAlignment.PowerLensPrefixTape
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance prefixJetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
open Even.Pieces Alarm.OffBall.Collar
open Board
set_option Elab.async false
set_option maxRecDepth 3700
variable {l : ℕ}

theorem prefix_rawJet (hw : ∀ᶠ u in 𝓝 w, s.Room u) (v : Input) (l : ℕ) :
    ∀ᵐ z ∂(ν₀).prod ν₀, h.rawJet v s.surface (prefixJoin l z) = h.rawJet v s.surface z.1 := by
  obtain ⟨d⟩ := drive_exists hw v
  have hd := (tendsto_nhdsWithin_iff.mp d.tends)
  have heq : Chord d.step (fun n => w + d.step n • v) (fun _ => w) w v :=
    Chord.directional _ hd.2 hd.1.snd_nhds tendsto_const_nhds
  have hd := h.raw_chord s.surface_coupled d.along (fun _ => h) heq
  filter_upwards [(prefixJoin_law P l).quasiMeasurePreserving.ae hd,
    Measure.quasiMeasurePreserving_fst.ae hd,h.prefix_raw l,
    ae_all_iff.mpr fun n => (d.along n).prefix_raw l] with z hp hq ha hg
  refine tendsto_nhds_unique (hp.vel.congr fun n => ?_) hq.vel
  change (d.step n)⁻¹ • ((d.along n).raw (prefixJoin l z) - h.raw (prefixJoin l z)) =
    (d.step n)⁻¹ • ((d.along n).raw z.1 - h.raw z.1)
  rw [ha,hg]

theorem prefix_jet (hw : ∀ᶠ u in 𝓝 w, s.Room u) (v : Input) (hj : j ≤ s.grid.k)
    (hl : j ≤ l) :
    ∀ᵐ z ∂(ν₀).prod ν₀, h.jet v s.surface j (prefixJoin l z) = h.jet v s.surface j z.1 := by
  induction j with
  | zero =>
    filter_upwards [h.prefix_rawJet hw v l] with z hz
    change h.initialJet v s.surface (prefixJoin l z) = h.initialJet v s.surface z.1
    rw [initialJet,initialJet,hz]
  | succ i ih =>
    filter_upwards [h.prefix_tape (show i < l from hl),
      ih (Nat.le_of_succ_le hj) (Nat.le_of_succ_le hl),
      prefix_sample W m.d.φ (Real.sqrt_pos.mpr (s.grid.pos (i+1))) hl] with z hm he ha
    let Q := fun u => h.maskRate i u v (h.jet v s.surface i u)
    have heq : Q (prefixJoin l z) = Q z.1 := by
      refine ContinuousMap.ext fun t => ?_
      refine h.maskRate_local (R:=0) (x:=t) hj v (h.match_layer ?_)
        (fun f _ => DFunLike.congr_fun he f) t ?_ ?_
      · rw [hm]
        exact fun _ _ _ => rfl
      · rw [dist_self,zero_add]; exact Real.sqrt_nonneg _
      · rw [Method.input,Method.input,aux_apply,aux_apply]
        exact congrArg (fun y : Field => (⌊A⌋₊:ℝ)⁻¹*(Real.sqrt (s.grid.t (i+1)))^2*(y t).re) ha
    change h.jet v s.surface i (prefixJoin l z) + s.update i (Q (prefixJoin l z)) =
      h.jet v s.surface i z.1 + s.update i (Q z.1)
    rw [heq,he]

theorem prefix_tangent (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j ≤ s.grid.k)
    (hl : j ≤ l) :
    ∀ᵐ z ∂(ν₀).prod ν₀, h.tangentJet j (prefixJoin l z) = h.tangentJet j z.1 := by
  let b := Module.finBasis ℝ Input
  filter_upwards [ae_all_iff.mpr fun i => h.prefix_jet hw (b i) hj hl] with z hz
  have he : (h.tangentJet j (prefixJoin l z)) = (h.tangentJet j z.1) := by
    refine b.ext fun i => ?_
    change onBasis b (fun u => h.jet u s.surface j) (prefixJoin l z) (b i) =
      onBasis b (fun u => h.jet u s.surface j) z.1 (b i)
    simpa [onBasis] using hz i
  exact he

end Room
end Gauge
end Critical.Shield.Method.Vary
end
