import Critical.TransitArcRooms
import Critical.AnnulusHeatEvent
import Critical.AnnulusPrepared
import PaperAlignment.PowerLensClosedEdge
import PaperAlignment.PowerLensCrudeFloor
import PaperAlignment.PowerLensCrudeInteger

/-! Construction of the actual board, its gauge, and the original-law height at the paper's integer n. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulCrudeResultulClosedGateulGateResultulMildResultiEarlierFaceConstructUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2300000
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
variable {σ : ℝ} (hσ : 0 < σ)
variable {x : UnitTorus} (X : TangentV)
local notation "fz" => s.grid.logPoint (j+1)
local notation "ft" => s.grid.t (j+1)
local notation "fr" => Real.sqrt (ft)


open Alarm.OffBall
open scoped ENNReal ProbabilityTheory

/-- At every large actual length A, use N=floor A for the annular mesh, powers,
    and input scale. The terminal safety event is the only filter. -/
theorem T_supp_crude_constructed (uσ : σ ≤ 1/100) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (K₀ : ℝ) (hK : 2 ≤ K₀) :
    letI : HeatRatio := ⟨σ,hσ,uσ.trans (by norm_num)⟩
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      ∃ γ > (0:ℝ), ∃ c : ℝ, 0 < c ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/5000 →
        ∃ (a : ℕ) (τ : ℝ), 0 < τ ∧ ∀ {M : ℝ}, 0 < M → ∀ v o : ℕ,
        ∀ᶠ A in atTop, ∃ s : Gauge W φ m B A,
          ∀ {x₀ : State}, Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) →
          let N := (⌊A⌋₊:ℝ)
          ∃ d : Board s (-A,x₀,0) N θ M,
          d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) ∧
          ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) {a₁ b₁ : ℝ}, |a₁| ≤ A → |b₁| ≤ A → ∀ x : TangentV,
          let X := Tangent.Match.trial a₁ b₁ x₀.2.1 x
          let H := trialInput x₀.2.1 ⌊A⌋₊ x
          (d.ShortPointOrders hσ X 128 (Real.exp (c*N)*H) ∧
           d.AllCellOrders X 128 (Real.exp (c*N)*H) ∧ d.ShortTailInteger hσ X 128 H γ c) ∧
          (∀ {i} (hi : i ≤ Tangent.Radii.count N A θ), d.mildFullPeak hσ hi X ≠ ⊤) ∧
          (∀ y : ℝ, Tangent.Radii.radius N A θ k ≤ Real.exp y →
            Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) → ∀ e : s.Shot y,
            ∀ {i : ℕ}, k ≤ i → i ≤ k+1 → ∀ (hi : i ≤ Tangent.Radii.count N A θ) (z : PT),
              d.MildFaceFineFront hσ hi X e k a v o H K₀ τ z ∧
              d.GateSuppression y (d.shortRowEntry hσ hi X e.bound e.arc z)
                (d.mildFullMajor hσ X H k) v o) ∧
          ∀ {j : ℕ} (hj : j < s.grid.k),
            Tangent.Radii.radius N A θ k ≤ Real.exp (s.grid.logPoint (j+1)) →
            Real.exp (s.grid.logPoint (j+1)) ≤ Tangent.Radii.radius N A θ (k+1) →
            ∀ {i : ℕ}, k ≤ i → i ≤ k+1 →
              (Real.exp (s.grid.logPoint (j+1)) = Tangent.Radii.radius N A θ (k+1) →
                i = k+1 ∧ k+1 < Tangent.Radii.count N A θ) →
            ∀ (hi : i ≤ Tangent.Radii.count N A θ) (z : PT),
              d.ClosedPost hσ X hi hj k a v o H K₀ τ z := by
  letI : HeatRatio := ⟨σ,hσ,uσ.trans (by norm_num)⟩
  have htiny : ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ 1/100000000 :=
    nhdsWithin_le_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/100000000))
  filter_upwards [lens_certified_full_integer hσ uσ W φ K₀ hK,htiny] with β hp hβ
  filter_upwards [hp] with B hp
  obtain ⟨q,m,⟨family⟩,hM,he⟩ := hp
  obtain ⟨γ,hγ,c,hc',htr⟩ := T_crude_short_physical hσ uσ W φ m B family
    (by norm_num : (0:ℝ) < 128)
  refine ⟨q,m,γ,hγ,2*c,by positivity,?_⟩
  filter_upwards [he] with R he
  filter_upwards [he,eventually_gt_atTop (0:ℝ)] with J he hJ
  intro θ hθ hθ'
  obtain ⟨a,τ,ht',he⟩ := he hθ
  refine ⟨a,τ,ht',?_⟩
  intro M hM' v o
  have ht₁ : θ ≤ 1 := hθ'.trans (by norm_num)
  obtain ⟨N₀,h₀'⟩ := eventually_atTop.1 (((htr |M|).and (he M v o)).and ((Tangent.Radii.fits hθ ht₁).and
    ((Tangent.Radii.prepared hθ hM').and (Tangent.Radii.regime (le_refl 0) hθ hθ'))))
  filter_upwards [hM,Gauge.rooms_of_safe W φ m B (2*J) hM (by positivity),
    eventually_ge_atTop (N₀+1),eventually_ge_atTop (2:ℝ)] with A hg hr h₁ h₂
  obtain ⟨s⟩ := hg
  refine ⟨s,?_⟩
  intro x₀ hx hrun N
  have hn : N₀ ≤ N := by unfold N;linarith only [h₁,Nat.lt_floor_add_one A]
  have hw : ∀ᶠ u in 𝓝 (-A,x₀,(0:State)), s.Room u := hr s
    (by change A ≤ - -A;rw [neg_neg]) (by change - -A ≤ (⌊A⌋₊:ℝ)+1;rw [neg_neg];exact (Nat.lt_floor_add_one A).le)
    (by change Trajectory.Body.Safe β (2*J) (- -A) x₀; rwa [neg_neg])
  obtain ⟨⟨htc,he⟩,hf,hgrid,hreg⟩ := h₀' N hn
  have fit := hf (Nat.floor_le (by linarith only [h₂] : 0 ≤ A))
    (by linarith only [h₂,Nat.lt_floor_add_one A])
  have hm : MeasurableSet (Set.univ : Set (ℕ → Ω)) := MeasurableSet.univ
  let d := Board.create fit hβ hw (hgrid fit) hm
  have hdg := create_good_of_monotone fit hβ hw (hgrid fit) hm
    (fun _ hi => d.level_le le_rfl hi hreg)
  have hc : d.FilteredAtEnd := ⟨Set.univ,hdg,permitted_univ m A P⟩
  refine ⟨d,hdg.trans (Set.inter_univ _),?_⟩
  intro k hk a₁ b₁ ha hb x X H
  obtain ⟨hf,hfront,hback⟩ := he d hreg hx hrun hc hk ha hb x
  obtain ⟨hw',hg',hq⟩ := d.earlier_board_strength hx
  obtain ⟨hpt,hce,hse⟩ := htc d le_rfl hreg hw' hg' hq ha hb x
  refine ⟨d.crude_floor_price hσ hc' hpt hce hse,hf,hfront,?_⟩
  intro j hj hl hu i hi₁ hi₂ hEq hi z
  rcases hu.eq_or_lt with heq | hlt
  · obtain ⟨rfl,hnext⟩ := hEq heq
    have hr := d.fit.pos hk
    have hup : Real.exp (s.grid.logPoint (j+1)) < Tangent.Radii.radius N A θ (k+1+1) :=
      heq.trans_lt ((one_lt_div hr).mp ((by norm_num : (1:ℝ) < 16).trans_le
        (hreg.bounds d.fit hnext).1))
    have hpost := (he d hreg hx hrun hc hnext ha hb x).2.2 hj heq.ge hup
      le_rfl (Nat.le_succ _) hi z
    exact d.closed_post_step hσ X hreg hk hj z hpost
  exact hback hj hl hlt hi₁ hi₂ hi z




end Board
end Gauge
end Critical.Shield.Method.Vary
end

