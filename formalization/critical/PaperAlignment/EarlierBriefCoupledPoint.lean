import PaperAlignment.EarlierBriefCoupled

/-! Coupled transport on the selected common boundary, jointly with the original restart and moment errors. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierBriefCoupledPointUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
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
variable {y : ℝ} (e : s.Shot y)


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

variable {K₂ Z : ℝ} {hk : k < endIndex}
local notation "n₀" => (⌊A⌋₊:ℝ)
open Alarm.OffBall Alarm.OffBall.Collar

def BriefCoupledPoint (D : Set (ℕ → Ω)) {δ : ℝ} {hd : 0 < δ}
    (b : BriefFullRule q hd) (g : EarlierDrift) (L : ℝ)
    (hk : k < endIndex) (d : Board s w N θ M)
    (e : s.Shot y) (X : TangentV) (Z : ℝ) (n : ℕ) (E Y : (ℕ → Ω) → ℝ) : Prop :=
  ∀ (x : UnitTorus) (R U : ℝ), L*Real.exp y ≤ R →
    R + m.padding φ d.room.self_of_nhds.data.i s.grid (s.grid.firstFace y) ≤ U →
    ∀ᵐ w' ∂twins W (testing U x), w'.1 ∈ d.good → w'.2 ∈ d.good → w'.1 ∉ D → w'.2 ∉ D →
    ∀ p : PT, dist x p.1 ≤ R/240 → dist x p.2 ≤ R/240 →
    ∃ a : Fin (2*(2*n)+1),
      let i := candidate θ (chosenPower Z) k a
      let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) a.val).trans hk.le
      let f := largePower θ (chosenPower Z) (2*n)
      Real.exp y/(n₀)^f ≤ rad i ∧ rad i ≤ Real.exp y/(n₀)^Z ∧
      d.BriefCoupledAt hi e hd g (f*2) p R w'.1 w'.2 ∧
      ∀ v, v = w'.1 ∨ v = w'.2 →
        pulseLoss (d.point e).S (d.site hi).S (g.L*A^2) A g.γ*
          ((d.site hi).S*‖d.current hi hi X v‖) ≤ Y v ∧
        (d.BriefCutAt hi e X b.single f p v (E v)) ∧
        (∀ x, d.ChangeCells i hi X y n x v) ∧
        (∀ l : ℕ, i ≤ l → ∀ hl : l ≤ endIndex,
          d.shortRowEntry hd hl X e.bound e.arc p v =
          d.shortPointOld e hd hi X v p - Reading.shortJump (d.point e) hd v
            (-(scaling w A (r₀) X) • d.changeSum y hi X v) p +
            ∑ j ∈ Finset.Ico i l, Reading.shortReport (d.point e).positive hd (d.pointMotion e j X v) p)

variable {d} in
theorem brief_coupled_point {D : Set (ℕ → Ω)} {δ : ℝ} {hd : 0 < δ}
    {b : BriefFullRule q hd} {g : EarlierDrift} {L : ℝ}
    {hk : k < endIndex} {e : s.Shot y} {X : TangentV} {Z : ℝ} {n : ℕ} {E Y : (ℕ → Ω) → ℝ}
    {g₀ : TrueRule q} {K₂ : ℝ}
    (t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g₀ K₂)
    (hd' : δ ≤ 1/100) (hdA : 1/δ+1 ≤ A)
    (hr : Regime C N θ) (hA : 10 ≤ A) (hZ : 30 ≤ Z)
    (hl : rad k ≤ Real.exp y) (hu : Real.exp y ≤ rad (k+1))
    (hcut : BriefCutPoint D b hk d e X Z n E)
    (hY : ∀ᵐ z ∂ν₀, ∀ a : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k a
        let hi : i ≤ endIndex := (candidate_le _).trans hk.le
        let b := d.site hi
        let T := d.current hi hi X z
        pulseLoss (d.point e).S b.S (g.L*A^2) A g.γ*(b.S*‖T‖) ≤ Y z)
    (hL : 1 ≤ L)
    (hraw : ∀ {x : UnitTorus} {R U : ℝ}, L*Real.exp y ≤ R →
        R + m.padding φ d.room.self_of_nhds.data.i s.grid (s.grid.firstFace y) ≤ U →
        ∀ᵐ p ∂twins W (testing U x),
          g.briefTest hd d.room.self_of_nhds e.bound e.arc R x p.1 p.2) :
    BriefCoupledPoint D b g L hk d e X Z n E Y := by
  obtain ⟨P₀,hp,h⟩ := hcut
  intro x R U hR hU
  have hr₀ := (mul_pos (zero_lt_one.trans_le hL) (Real.exp_pos _)).le.trans hR
  let hinfo := (OffBall.rawInfo W (testing U x)).le
  filter_upwards [(Twin.first ν₀ hinfo).quasiMeasurePreserving.ae (hp.and hY),
    (Twin.second ν₀ hinfo).quasiMeasurePreserving.ae (hp.and hY), hraw hR hU]
    with z h₁ h₂ h₃ hz hz' hD hD' p hx hx'
  obtain ⟨a,hal,hau,_,hv⟩ := h z.1 z.2 h₁.1 h₂.1 hz hz' hD hD' p
  let i := candidate θ (chosenPower Z) k a
  have hi : i ≤ k := candidate_le _
  have hi' := hi.trans_lt hk
  have hb := d.brief_scale_separation hi'.le e hA hZ hd hdA hau
  have hn := d.point_ratios hi'.le e hA hZ hal hau
  obtain ⟨hl',hh⟩ := (brief_drift_symmetry b t hdA hr hA hZ hl hu a (p:=p) hal hau
    (fun v hw => (hv v hw).2.2.1) x R hr₀ h₃).2 hx hx'
  refine ⟨a,hal,hau,brief_coupled_report (d:=d) (hi:=hi'.le) (e:=e) (g:=g) (p:=p)
    hr₀ t.slender (hd'.trans (by norm_num)) hl' hh hb hn.2,
    fun v hw => ⟨?_,(hv v hw).1,(hv v hw).2.1,(hv v hw).2.2.2⟩⟩
  rcases hw with rfl | rfl
  · exact h₁.2 a
  · exact h₂.2 a

#print axioms brief_coupled_point


end Board
end Gauge
end Critical.Shield.Method.Vary
end