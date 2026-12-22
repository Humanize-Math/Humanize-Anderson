import PaperAlignment.EarlierUniPairFunds
import PaperAlignment.EarlierUniSigned

/-! Reserve on each side controls both absolute and relative tails. The common lit levels depend only on the two environments. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniPairReserveUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local notation "EP" => Op × Input × (ℕ → Op)
local notation "CRow" => C(UnitTorus,ℝ)
local notation "obs" => s.grid.firstFace y
local notation "n₀" => (⌊A⌋₊:ℝ)
variable {v : ℕ → Ω} {X : TangentV} {O : EP}
variable {σ : ℝ} {a : EarlierDrift} {x : UnitTorus} {p : PT}
open SignedKernel

open Alarm.OffBall Alarm.Selection
variable {κ G Y m₀ D δ ξ F c Z γ S U J₀ : ℝ} {w₀ z z' : ℕ → Ω} {H : Finset ℕ}
variable {b : UnitTorus} {d} {e}
local notation "jt" => s.grid.t (j+1)

variable {ω T E α C' : ℝ} {O' : EP}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))
local notation "t₀" => s.grid.t (j+1)

variable {hσ : 0 < σ} {uσ : σ ≤ 1/100} {g : EarlierDrift}
variable {δ₀ C₀ K' : ℝ} {Y₁ Y₂ : EP → ℝ}

include e in
theorem uni_lit_list {O O' : EP} {hi : i ≤ endIndex} {X : TangentV}
    (hz : d.ChangeCells i hi X y n x z) (hz' : d.ChangeCells i hi X y n x z') :
    let I := Finset.Ico (ind i) (obs)
    let Q := d.uniRate z O
    let U := d.uniRate z' O'
    ∃ H : Finset ℕ, H.card ≤ 2*n ∧ H ⊆ I ∧
      (∀ j ∈ H, d.EarlierLit x y z z' j) ∧
      simultaneousCharges s x y I H Q U := by
  classical
  intro I Q U
  obtain ⟨V,hV,hv⟩ := hz
  obtain ⟨T,hT,ht⟩ := hz'
  let H := I.filter (d.EarlierLit x y z z')
  have hs : H ⊆ (V ∪ T).image Sigma.fst := by
    intro j hj
    obtain ⟨hj,a,ha,hm⟩ := Finset.mem_filter.mp hj
    set u : (l : ℕ) × Fin (s.grid.tiles l).n := ⟨j,(s.grid.tiles j).label a⟩
    refine Finset.mem_image.mpr ⟨u,?_,rfl⟩
    rw [Finset.mem_union]
    rcases hm with hm|hm
    · exact Or.inl (Classical.byContradiction fun hh => hm (hv _ hj _ ha hh).1)
    exact Or.inr (Classical.byContradiction fun hh => hm (ht _ hj _ ha hh).1)
  have hc : H.card ≤ 2*n := (Finset.card_le_card hs).trans
    (Finset.card_image_le.trans ((Finset.card_union_le _ _).trans (by omega)))
  have hh (j) (hj : j ∈ I) (hn : j ∉ H) (u) (hd : dist u x ≤ A^3*Real.exp y) :
      Q j u = 0 ∧ U j u = 0 := by
    have hh : ¬ ((h₀).mask j z u ≠ 0 ∨ (h₀).mask j z' u ≠ 0) := fun h => hn (Finset.mem_filter.mpr ⟨hj,u,hd,h⟩)
    push_neg at hh
    exact ⟨(h₀).vanishing _ _ _ _ _ hh.1,(h₀).vanishing _ _ _ _ _ hh.2⟩
  refine ⟨H,hc,Finset.filter_subset _ _,fun _ hj => (Finset.mem_filter.mp hj).2,?_⟩
  · intro R hR
    exact innerCharge_restrict fun j hj hn u hd => by
      obtain ⟨h₁,h₂⟩ := hh j hj hn u (hd.trans (innerCharge_window e hR (Finset.mem_Ico.mp hj).2))
      exact h₂.trans h₁.symm

def UniPairReserve (d : Board s w N θ M) (hi : i ≤ endIndex) (e : s.Shot y) (v : ℕ → Ω)
    (hσ : 0 < σ) (uσ : σ ≤ 1/100) (a g : EarlierDrift) (δ₀ δ ξ : ℝ) (Y : EP → ℝ) :=
  ∃ Y₁ Y₂, d.UniProvision hi y a δ₀ ξ v Y₁ ∧ d.UniProvision hi y g (δ/2) ξ v Y₂ ∧
    ∀ O, Y O = Y₁ O + Y₂ O + d.uniMist e i v hσ uσ O

theorem uni_pair_reserve (d : Board s w N θ M) (hi : i ≤ endIndex) (e : s.Shot y) (v : ℕ → Ω)
    (hσ : 0 < σ) (uσ : σ ≤ 1/100) (a g : EarlierDrift) (δ₀ δ ξ : ℝ) :
    ∃ Y, d.UniPairReserve hi e v hσ uσ a g δ₀ δ ξ Y := by
  obtain ⟨Y₁,h₁⟩ := d.uni_provision e hi a δ₀ ξ v
  obtain ⟨Y₂,h₂⟩ := d.uni_provision e hi g (δ/2) ξ v
  exact ⟨fun O => Y₁ O + Y₂ O + d.uniMist e i v hσ uσ O,Y₁,Y₂,h₁,h₂,fun O => rfl⟩

theorem UniPairReserve.cost {hi : i ≤ endIndex} {e : s.Shot y}
    (h : d.UniPairReserve hi e v hσ uσ a g δ₀ δ ξ Y₁) : Cost Y₁ := by
  obtain ⟨B,V,hB,hV,hY⟩ := h
  rw [funext hY]
  exact (hB.1.sum hV.1).sum (d.uni_mist_cost e i v hσ uσ)

theorem UniPairReserve.parts {hi : i ≤ endIndex} {e : s.Shot y}
    (h : d.UniPairReserve hi e v hσ uσ a g δ₀ δ ξ Y₁) (O : EP) :
    d.uniLoss hi y g O ≤ Y₁ O ∧ d.uniMist e i v hσ uσ O ≤ Y₁ O ∧
    ∀ j ∈ Finset.Ico (ind i) (s.grid.firstFace y), d.uniTail i v (δ/2) ξ j O ≤ Y₁ O := by
  obtain ⟨B,V,hB,hV,hY⟩ := h
  have hb := hB.1.nonneg O
  have hv := hV.1.nonneg O
  have hm := (d.uni_mist_cost e i v hσ uσ).nonneg O
  have hp := (hV.2 O (Y₁ O)).mp (by rw [hY]; linarith only [hb,hm])
  exact ⟨hp.1,by rw [hY]; linarith only [hb,hv],hp.2⟩

theorem UniPairReserve.pay {hi : i ≤ endIndex} {e : s.Shot y} {B₁ B₂ B₃ : ℝ}
    (h : d.UniPairReserve hi e v hσ uσ a g δ₀ δ ξ Y₁)
    (h₁ : d.BriefWarmReserve hi X y a δ₀ ξ v B₁)
    (h₂ : d.BriefWarmReserve hi X y g (δ/2) ξ v B₂)
    (h₃ : d.mildMist hσ uσ y hi X v ≤ B₃) :
    Y₁ (d.uniPhysical hi X v) ≤ B₁+B₂+B₃ := by
  obtain ⟨T,V,hT,hV,hY⟩ := h
  rw [hY,d.uni_mist_physical]
  exact add_le_add (add_le_add (d.uni_provision_physical e hT h₁)
    (d.uni_provision_physical e hV h₂)) h₃


end Board
end Gauge
end Critical.Shield.Method.Vary
end