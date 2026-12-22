import PaperAlignment.EarlierWitness

/-! A common full-measure set for the earlier-boundary expansion, valid under arbitrary couplings. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3200000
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
variable {θ C : ℝ} {i j k l n f p : ℕ}
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0

local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces



variable {Z K₂ y : ℝ}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "idx" => Fin (2*(2*n)+1)
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "which" => candidate θ (chosenPower Z) k
local notation "PT" => UnitTorus × UnitTorus



local notation "depth" => historyDepth θ (chosenPower Z) (2*n)



local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

def SimultaneousPoint (D : Set (ℕ → Ω)) {d : Board s w N θ M} {hk : k < endIndex}
    {e : s.Shot y} {X : TangentV} {Z : ℝ} {n : ℕ} {g : TrueRule q} {K₂ : ℝ} (t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g K₂) (Y : (ℕ → Ω) → ℝ) : Prop :=
    ∃ P₀ : (ℕ → Ω) → Prop, (∀ᵐ z ∂ν₀, P₀ z) ∧ ∀ z z', P₀ z → P₀ z' → z ∈ d.good → z' ∈ d.good →
    z ∉ D → z' ∉ D →
    z ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
    z' ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
    ∀ p : PT, ∃ a : Fin (2*(2*n)+1),
      let i := candidate θ (chosenPower Z) k a
      let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) a.val).trans hk.le
      let r := Real.exp y
      let C' := pulsePrice (d.point e).S (d.site hi).S (g.L*A^2) A g.κ
      Real.exp y/(n₀)^(largePower θ (chosenPower Z) (2*n)) ≤ rad i ∧ rad i ≤ Real.exp y/(n₀)^Z ∧
      (∀ u ∈ ({p.1,p.2} : Set UnitTorus), ColumnsAt (d:=d) e hi g u z z') ∧
      ∀ v, v = z ∨ v = z' →
        (∃ V : PT → ℂ, PriceKernel p r g.κ
            ((legMass g.hκ*g.L)^2 * A^((largePower θ (chosenPower Z) (2*n))*2*5+6)) V ∧
          ‖d.pointOld e hi X v p - ∫ u, V u * Reading.report (d.site hi).positive
            (d.current hi hi X v) u ∂ν₂‖ ≤ scaling w A (r₀) X * Y v) ∧
        (∀ x, d.ChangeCells i hi X y n x v) ∧
        (∀ u ∈ ({p.1,p.2} : Set UnitTorus),
          d.room.self_of_nhds.Vacant v u (A^2*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1))) ∧
        (∀ l : ℕ, i ≤ l → ∀ hl : l ≤ endIndex,
          Reading.report (d.point e).positive (d.pointRow e hl X v) p =
          d.pointOld e hi X v p - Reading.jump (d.point e) v
            (-(scaling w A (r₀) X) • d.changeSum y hi X v) p +
            ∑ j ∈ Finset.Ico i l, Reading.report (d.point e).positive (d.pointMotion e j X v) p) ∧
        ∀ x : UnitTorus, dist p.1 x ≤ r → dist p.2 x ≤ r →
          ‖d.pointOld e hi X v p‖ ≤ scaling w A (r₀) X *
            (C' * (t.panel a).sum x r g.κ v + t.error v)



theorem simultaneous_earlier {D : Set (ℕ → Ω)} {d : Board s w N θ M} {hk : k < endIndex}
    {e : s.Shot y} {X : TangentV} {Z : ℝ} {n : ℕ} {g : TrueRule q} {K₂ : ℝ}
    (t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g K₂) (Y : (ℕ → Ω) → ℝ)
    (hr : Regime C N θ) (hA : 10 ≤ A) (hZ : 30 ≤ Z)
    (hl : rad k ≤ Real.exp y) (hu : Real.exp y ≤ rad (k+1))
    (hs : (n₀)^(largePower θ (chosenPower Z) (2*n)+2)*r₀ ≤ Real.exp y)
    (hD : ∀ z ∉ D, Cloud.RecentCells s.grid (fun r => d.room.self_of_nhds.mask r z)
      s.grid.k n (historyDepth θ (chosenPower Z) (2*n)))
    (hf : d.ChangesAt e hk X) (hY : ∀ᵐ z ∂ν₀,
        ∀ a : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k a
        let hi : i ≤ endIndex := (candidate_le _).trans hk.le
        let b := d.site hi
        let T := d.current hi hi X z
        z ∈ d.good → ∀ (z' : ℕ → Ω) (p : PT),
        (∀ u ∈ ({p.1,p.2} : Set UnitTorus), ColumnsAt (d:=d) e hi g u z z') →
        ∃ V : PT → ℂ, PriceKernel p (Real.exp y) g.κ
          ((legMass g.hκ*g.L)^2 * A^((largePower θ (chosenPower Z) (2*n))*2*5+6)) V ∧
          ‖d.pointOld e hi X z p - ∫ u, V u * Reading.report b.positive T u ∂ν₂‖ ≤
            scaling w A (r₀) X * Y z) : SimultaneousPoint D t Y := by
  have hc (z) (hz : z ∉ D) : Cloud.RecentCells s.grid (fun r => d.room.self_of_nhds.mask r z)
      (ind (k+1)) n (historyDepth θ (chosenPower Z) (2*n)) :=
    fun j hj hj' => hD z hz j (hj.trans (d.restart_level_open hk).le) hj'
  unfold ChangesAt at hf
  unfold SimultaneousPoint
  refine ⟨_,t.estimate.and (hf.and ((d.point_entries e X).and hY)),?_⟩
  intro z z' hz₀ hz₀' hz hz' hd hd' hs₁ hs₂ p
  obtain ⟨a,hal,hau,_,_,hv⟩ := d.common_boxes hr hk hA le_rfl hl hu hs p
    ((hc z hd).compact (by linarith only [hA])) ((hc z' hd').compact (by linarith only [hA]))
  let i := candidate θ (chosenPower Z) k a
  have hi : i ≤ k := candidate_le _
  have hi' := hi.trans_lt hk
  obtain ⟨_,hl',hu'⟩ := d.shot_between hk hl hu
  have hi'' := (d.level_le hk.le hi hr).trans hl'
  have hb := (d.point_ratios hi'.le e hA hZ hal hau).1
  have hh v (hw : v = z ∨ v = z') u (hm : u ∈ ({p.1,p.2} : Set UnitTorus)) :=
    d.point_vacant hi'.le hu hu' (hv v hw u hm)
  have hc' (v v' : ℕ → Ω) (hV : v = z ∨ v = z') (hV' : v' = z ∨ v' = z')
      (u : UnitTorus) (h : u ∈ ({p.1,p.2} : Set UnitTorus)) :
      ColumnsAt (d:=d) e hi'.le g u v v' := by
    have H := g.solve d.room.self_of_nhds hi'' e.bound
      (s.scheduled d.fit d.small hi'.le).arc e.arc (by linarith only [hA]) t.slender hb u v
      (hh v hV u h)
    exact ⟨H.1,fun x R hR hx => H.2 hR hx v' (hh v' hV' u h)⟩
  refine ⟨a,hal,hau,hc' z z' (.inl rfl) (.inr rfl),?_⟩
  intro v hw
  refine ⟨?_,?_,hv v hw,?_,?_⟩
  · rcases hw with rfl|rfl
    · exact hz₀.2.2.2 a hz z' p (hc' _ _ (.inl rfl) (.inr rfl))
    exact hz₀'.2.2.2 a hz' z p (hc' _ _ (.inr rfl) (.inl rfl))
  · rcases hw with rfl|rfl
    · exact d.point_cells hr hk hl hu (hc _ hd) a X
    exact d.point_cells hr hk hl hu (hc _ hd') a X
  · intro l hil hl''
    rcases hw with rfl|rfl
    · rw [hz₀.2.2.1 _ l hil hl'' p,d.point_report e hi'.le X _ p,hz₀.2.1 hz hs₁ i hi p]
    rw [hz₀'.2.2.1 _ l hil hl'' p,d.point_report e hi'.le X _ p,hz₀'.2.1 hz' hs₂ i hi p]
  intro x hx hy
  rcases hw with rfl|rfl
  · exact hz₀.1 a (d.safe _ hi' hz) _ _ hx hy (hh _ (.inl rfl))
  exact hz₀'.1 a (d.safe _ hi' hz') _ _ hx hy (hh _ (.inr rfl))

#print axioms simultaneous_earlier
end Board
end Gauge
end Critical.Shield.Method.Vary