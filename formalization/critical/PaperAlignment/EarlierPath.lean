import PaperAlignment.EarlierAll

/-! Vanishing of long paths in the union of two actual insertion patterns. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2600000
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



variable {Z K₂ y : ℝ}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "idx" => Fin (2*(2*n)+1)
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "which" => candidate θ (chosenPower Z) k
local notation "PT" => UnitTorus × UnitTorus




theorem path_stays (h : (p : ℝ) ≤ A) {u : ℕ → UnitTorus}
    (hu : ∀ j < p, dist (u (j+1)) (u j) ≤ A^2*Real.exp y)
    (hj : j ≤ p) : dist (u j) (u 0) ≤ A^3*Real.exp y := by
  have hb (l : ℕ) (hl : l ≤ p) : dist (u l) (u 0) ≤ (l:ℝ)*(A^2*Real.exp y) := by
    induction l with
    | zero => simp
    | succ l ih =>
      refine (dist_triangle _ (u l) _).trans ((add_le_add (hu l hl) (ih (by omega))).trans_eq ?_)
      push_cast
      ring
  exact (hb j hj).trans ((mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr hj).trans h) (by positivity)).trans_eq (by ring))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem missing_joint {U V : Finset (((l : ℕ) × Fin (s.grid.tiles l).n))} (hU : U.card ≤ n) (hV : V.card ≤ n)
    {F : ℕ → ℕ} (hF : StrictAntiOn F ↑(Finset.range (2*n+1))) :
    ∃ b < 2*n+1, ∀ c : Fin (s.grid.tiles (F b)).n, (⟨F b,c⟩ : ((l : ℕ) × Fin (s.grid.tiles l).n)) ∉ U ∧
        (⟨F b,c⟩ : ((l : ℕ) × Fin (s.grid.tiles l).n)) ∉ V := by
  let L : Finset ℕ := (U ∪ V).image Sigma.fst
  have hL : L.card ≤ 2*n := Finset.card_image_le.trans
      ((Finset.card_union_le _ _).trans (by omega))
  obtain ⟨b,hb,hb'⟩ : ∃ b < 2*n+1, F b ∉ L := by
    by_contra! h
    have hs : (Finset.range (2*n+1)).image F ⊆ L := by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      exact h _ (Finset.mem_range.mp hb)
    have hh := Finset.card_le_card hs
    rw [Finset.card_image_of_injOn hF.injOn,Finset.card_range] at hh
    omega
  refine ⟨b,hb,?_⟩
  intro c
  have hn : (⟨F b,c⟩ : ((l : ℕ) × Fin (s.grid.tiles l).n)) ∉ U ∪ V :=
    fun hc => hb' (Finset.mem_image.mpr ⟨_,hc,rfl⟩)
  simpa only [Finset.mem_union,not_or] using hn

variable {x : UnitTorus} {z z' : ℕ → Ω}

theorem changes_stop {hi : i ≤ endIndex} {X : TangentV} {F : ℕ → ℕ}
    (hz : d.ChangeCells i hi X y n x z) (hz' : d.ChangeCells i hi X y n x z')
    (hF : StrictAntiOn F ↑(Finset.range (2*n+1)))
    (hr : ∀ b < 2*n+1, F b ∈ Finset.Ico (ind i) (s.grid.firstFace y)) :
    ∃ b < 2*n+1, ∀ v, v = z ∨ v = z' → ∀ u, dist u x ≤ A^3*Real.exp y →
      (h₀).mask (F b) v u = 0 ∧ d.inserted hi X v (F b) u = 0 := by
  obtain ⟨U,hU,hu⟩ := hz
  obtain ⟨V,hV,hv⟩ := hz'
  obtain ⟨b,hb,ha⟩ := missing_joint (s:=s) hU hV hF
  refine ⟨b,hb,?_⟩
  intro v hw u hd
  rcases hw with rfl|rfl
  · exact hu _ (hr b hb) u hd (ha _).1
  · exact hv _ (hr b hb) u hd (ha _).2

theorem first_stop {e : s.Shot y} {D : Set (ℕ → Ω)} {Y : (ℕ → Ω) → ℝ} {F : ℕ → ℕ}
    (he : d.BareObservation e D n Y) (hz : z ∉ D) (hz' : z' ∉ D) (x : UnitTorus)
    (hF : StrictAntiOn F ↑(Finset.range (2*n+1)))
    (hr : ∀ b < 2*n+1, F b < s.grid.firstFace y) :
    ∃ b < 2*n+1, ∀ v, v = z ∨ v = z' → ∀ u, dist u x ≤ A^3*Real.exp y →
      (h₀).mask (F b) v u = 0 ∧ ∀ X, d.firstInsert X v (F b) u = 0 := by
  obtain ⟨U,hU,hu⟩ := he.1 z hz x
  obtain ⟨V,hV,hv⟩ := he.1 z' hz' x
  obtain ⟨b,hb,ha⟩ := missing_joint (s:=s) hU hV hF
  refine ⟨b,hb,?_⟩
  intro v hw u hd
  rcases hw with rfl|rfl
  · exact hu _ (hr b hb) u hd (ha _).1
  · exact hv _ (hr b hb) u hd (ha _).2


end Board
end Gauge
end Critical.Shield.Method.Vary