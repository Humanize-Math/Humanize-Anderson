import PaperAlignment.EarlierFaceResult

/-! Microscopic switch with the just-inserted motion retained. Here it suffices to check only motions strictly preceding the cut, which also handles its successor. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierFaceMotionUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces
open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
open Shot
variable {x : UnitTorus} (X : TangentV)
local notation "fz" => s.grid.logPoint (j+1)
local notation "ft" => s.grid.t (j+1)
local notation "fr" => Real.sqrt (ft)

theorem face_current_step (hi : i ≤ endIndex) (hj : j < s.grid.k)
    (hl : ∀ l < i, (ind l) ≤ j) :
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (j+1) →
      d.driver hi X (j+1) z - d.driver hi X j z = s.update j (d.pastRate hi X j z) := by
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  let v := forward (r₀) w.2.1.2.1 X
  have hoff : (d.motion hi X).off (j+1) := by
    refine (d.motion_off hi X _).mpr ?_
    exact fun k hk => Nat.lt_succ_of_le (hl k hk)
  have he : ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (j+1) →
      d.supplied X hi (j+1) z - d.supplied X hi j z = s.update j (d.pastRate hi X j z) :=
    (d.motion hi X).aligned c d.room hj (by linarith only [s.large]) hoff v
  filter_upwards [he] with z hz
  rw [d.face_supplied X hi,d.face_supplied X hi]
  exact hz

theorem face_current_silent (hi : i ≤ endIndex) (hj : j < s.grid.k)
    (hl : ∀ l < i, (ind l) ≤ j) (x : UnitTorus) :
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (j+1) → (h₀).Quiet (j+1) 0 x z →
      let a := (h₀).contact hj.le (s.grid.arc_right j)
      let b := (h₀).contact hj (s.grid.arc_left (j+1))
      EarlierOn x (A^2*(fr)) (b.b.V z-a.b.V z) 0 ∧
      EarlierOn x (A^2*(fr)) (d.driver hi X (j+1) z - d.driver hi X j z) 0 := by
  filter_upwards [d.face_current_step X hi hj hl] with z hz hs hq a b
  have hA : 4 ≤ A^2 := by nlinarith only [s.large]
  have hm (u : UnitTorus) (hu : dist u x ≤ A^2*(fr)/5+(fr)) : (h₀).mask j z u = 0 :=
    hq j (Nat.lt_succ_self j) (by simp) u (by
      linarith only [hu,mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg (ft)), Real.sqrt_nonneg (ft)])
  constructor
  · have he : b.b.V z - a.b.V z = s.update j ((h₀).mask j z) := (h₀).jump_value j z
    rw [he]
    exact face_update_quiet _ hm
  rw [hz hs]
  exact face_update_quiet _ (fun u hu => (h₀).vanishing j z _ _ u (hm u hu))

theorem face_current_quiet (hi : i ≤ endIndex) (hj : j < s.grid.k)
    (hl : ∀ l < i, (ind l) ≤ j) (hs : Alarm.Thermal.Slender (fz)) (p : PT)
    (hd : dist p.1 p.2 ≤ A^2*(fr)/240) :
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (j+1) → (h₀).Quiet (j+1) 0 p.1 z →
      let a := (h₀).contact hj.le (s.grid.arc_right j)
      let b := (h₀).contact hj (s.grid.arc_left (j+1))
      let V := forward (r₀) w.2.1.2.1 X
      let F := earlierLegFee b z V.2.1 (d.driver hi X (j+1) z)
      let R := A^2*(fr)
      ‖d.faceEntry hi X hj p z‖ ≤ earlierBill (earlierC q) β a.S F
        (earlierGain (fr) R (earlierDecay q) (b.b.V z-a.b.V z) 0)
        (earlierGain (fr) R (earlierDecay q) (d.driver hi X (j+1) z - d.driver hi X j z) 0) := by
  filter_upwards [d.face_current_silent X hi hj hl p.1] with z hz hz₀ hq a b V F R
  obtain ⟨_,hδ,hf⟩ := (Room.compact_pulse q).choose_spec.choose_spec
  have he : Real.exp (fz) = (fr) := by
    rw [Mesh.logPoint,min_eq_left hj,Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _))]
  have ha : a.S ≤ 1 := by
    change RealAxis.HeatSymbol.time (-(fz)) ≤ 1
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact pow_le_one₀ (Real.exp_pos _).le hs.1
  have ht := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  have hc : ∀ u, CompactInput (a.G z (normalPulse a u)) u (fr) (earlierC q/a.S) (earlierDecay q) := by
    rw [←he]
    exact hf (h₀) hj.le (s.grid.arc_right j) hs a.positive le_rfl z
  exact face_sandwich (a:=a) (b:=b) (p:=p) rfl rfl (fun _ => rfl) V.2.1 ht (by positivity)
    (by rw [dist_self]; positivity) hd ha hδ.le le_rfl le_rfl
    (hz hz₀ hq).1 (hz hz₀ hq).2 hc



variable {D : Set (ℕ → Ω)} {H c : ℝ}

theorem face_current_high (hi : i ≤ endIndex) (hj : j < s.grid.k)
    (hl : ∀ l < i, (ind l) ≤ j) (hs : Alarm.Thermal.Slender (fz)) (p : PT)
    (hd : dist p.1 p.2 ≤ A^2*(fr)/240)
    (ha : s.Account (Real.exp (2*A))) (hh : d.Higher X 256 H c)
    (hD : MeasurableSet D)
    (he : ∀ z ∈ D, z ∈ (h₀).safe (j+1) ∧ (h₀).Quiet (j+1) 0 p.1 z) :
    Bound ν₀ 256 (D.indicator (d.faceEntry hi X hj p)) (faceQuietRate q A c * H) := by
  let L := Real.exp (c*A)*H
  let V := forward (r₀) w.2.1.2.1 X
  have hL : 0 ≤ L := (norm_nonneg _).trans hh.1
  have hv : ‖kinetic V.2.1‖ ≤ L :=
    (norm_snd_le V.2.1.2).trans ((norm_snd_le V.2.1).trans
      ((norm_fst_le V.2).trans ((norm_snd_le V).trans hh.1)))
  have hb (l : ℕ) (hl : l ≤ s.grid.k) : Capped ν₀ 256 (d.driver hi X l) (L+L) :=
    (hh.2.1 l hl).sub (hh.2.2 hi l hl) (by decide)
  obtain ⟨U,hU,hU'⟩ := hb j hj.le
  obtain ⟨T,hT,hT'⟩ := hb (j+1) hj
  have h₁ : Bound ν₀ 256 (fun _ => L) L := Bound.constant (Real.norm_of_nonneg hL).le
  have h₂ := (h₁.add hU (by decide)).add hT (by decide)
  let Y := Real.exp (8*A)
  let G := facePrice q * Y^2 * Real.exp (-(earlierDecay q*(A^2/10)))
  have hG : 0 ≤ G := mul_nonneg (mul_nonneg (face_price_nn q) (sq_nonneg _)) (Real.exp_pos _).le
  have hm : AEStronglyMeasurable (d.faceEntry hi X hj p) ν₀ :=
    (d.rowEntry_measured_global hi X hj (s.grid.arc_left (j+1)) p).sub
      (d.rowEntry_measured_global hi X hj.le (s.grid.arc_right j) p)
  refine (h₂.weighted hG (hm.indicator hD) ?_).mono (le_of_eq ?_)
  · filter_upwards [hU',hT',d.face_current_quiet X hi hj hl hs p hd] with z h₃ h₄ h₅
    by_cases hz : z ∈ D
    · rw [Set.indicator_of_mem hz]
      have hY : 1 ≤ Y := Real.one_le_exp_iff.mpr (by linarith only [s.pos])
      have hw : q.setup.potential/s.startTime ≤ Y := ha.spread.trans_eq (by
        unfold Y; rw [←Real.exp_nat_mul]; push_cast; congr 1; ring)
      have hU₀ := (norm_nonneg _).trans h₃
      have hT₀ := (norm_nonneg _).trans h₄
      have hZ : 0 ≤ L+U z+T z := by positivity
      rw [Real.norm_of_nonneg hZ]
      let a := (h₀).contact hj.le (s.grid.arc_right j)
      let b := (h₀).contact hj (s.grid.arc_left (j+1))
      have ht : a.S ≤ 1 := by
        change RealAxis.HeatSymbol.time (-(fz)) ≤ 1
        rw [RealAxis.HeatSymbol.time,neg_neg]
        exact pow_le_one₀ (Real.exp_pos _).le hs.1
      have hV : ‖a.b.V z‖ ≤ Y := ((h₀).bounded hj.le (restore W z)).trans hw
      have hW : ‖b.b.V z‖ ≤ Y := ((h₀).bounded hj (restore W z)).trans hw
      exact (h₅ (he z hz).1 (he z hz).2).trans
        (face_price_bound (A:=A) (b:=b) (v:=V.2.1) q hY hZ (Real.sqrt_pos.mpr (s.grid.pos _))
          ht ht hW hV (h₄.trans (by linarith only [hL,hU₀]))
          (h₃.trans (by linarith only [hL,hT₀])) (hv.trans (by linarith only [hT₀,hU₀])))
    rw [Set.indicator_of_not_mem hz,norm_zero]
    exact mul_nonneg hG (norm_nonneg _)
  unfold G Y faceQuietRate L
  ring


end Board
end Gauge
end Critical.Shield.Method.Vary
end