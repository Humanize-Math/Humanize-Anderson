import PaperAlignment.ShapeMovedGuard
import PaperAlignment.ShapeMovedTrack
import Critical.AnnulusFreeRarePaired
import PaperAlignment.ShapeSolveAccount
import PaperAlignment.ShapeMovedAlarm

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedPassOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4



variable {σ g H M R : ℝ} {X : Bloc}

open Tangent.Match.ShapeSolve Tangent.Radii
variable {τ c : ℝ} {board₀ : Sensor ν₀ N A τ}
local notation "rad" => Tangent.Radii.radius N A τ
local notation "endIndex" => Tangent.Radii.count N A τ
local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => F.grid.firstFace (rtime i))
local notation "history" => shapeRecords h (rad 0) X

open Cubic.Warm
open Board (Reachable ReadySwitch)
variable {C M' J R' : ℝ} (board : Board (F.pinned r₀) w N τ M)
local notation "stage" => (F.pinned r₀)
local notation "stageRoom" => board.room.self_of_nhds



variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] Room.dual

open Match.ShapeSolve
open Board (PointRoom)
open Tangent.Match
local notation "d₀" => shapeSensor board.room board.fit board.small (upperValue board)
local notation "j₀" => F.grid.firstFace (-Critical.Budget.a*A)


namespace Move
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ENNReal ScoreNoise ContinuousMap
open Board
open Tangent.Even Even.Pieces
variable {k i : ℕ} {K : ℝ}
local notation "endLevel" => Seed.Mesh.firstFace (Gauge.grid (F.pinned r₀)) (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A τ j
local notation "lag" => lattice N A τ (j+1)
local notation "L₁" => annulus N τ
local notation "C₁" => FreeSum.Cell (ord)
local notation "PT" => UnitTorus × UnitTorus
local notation "rₓ" => Tangent.Radii.radius N A τ 0
local notation "restart₀" => installed_pair board.room board.fit board.small
  (upperValue board) (oldValue board)
local notation "μ₀" => Sensor.law (d₀) (j+1)
local notation "site" => shapeCell board.room board.fit board.small
local instance movedPassSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedPassBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Shot.Thermal Shot.Backheat Room
open Trajectory (direction)
open TwoLoop.Return.Difference
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {l n r o : ℕ} {L : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ]
local notation "π₀" => coord (endLevel+1)
local notation "Dᵣ" => UnitTorusDomain
local notation "ρ₀" => TwoLoop.Return.FinitePart.segment φ ψ (Subtype.val r₀) (Subtype.property r₀)

open Shot
theorem paired_reports (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B)
    (a : PulseLensCharges q) (b : PulseInitial q)
    (hM : relayWidth a ≤ M) (hM' : 0 < M) (hτ : 0 < τ) (c : ℝ)
    (o : ℕ) (ho : 1 ≤ o) (hsize : relayThreshold b.γ o ≤ M) :
    ∀ᶠ N in atTop, ∀ {A C J : ℝ} {w : Input} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} (board : Board (F.pinned r₀) w N τ M),
      DecisionJets W (TwoLoop.Return.FinitePart.segment φ ψ r₀.val r₀.property) m B → board.DecisionSignals → w ∈ Plate β J A →
      Regime C N τ → ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A τ),
      ∀ {X : Bloc} {H : ℝ}, 0 < H → Full board X 128 H c →
      board.room.self_of_nhds.Activation (level (F.pinned r₀) N τ j)
        (Real.exp (-A/50)) →
      (j ≤ pdepth τ 32 → relayWindow board X hj.le H (A^o)) →
      RangeBudget board (k:=j) X hj H (a.κ/12000) le_rfl → (∀ {k : ℕ}, ∀ hk : k+1=j, ∀ h : k < Tangent.Radii.count N A τ,
        PriorHeat board h X H) →
      ∀ {D : ℕ} {c' : ℝ}, ShelterBound board hj X H D c' →
      ∀ (t : UnitTorus) (i : Local.Lattice.Site (Tangent.Radii.order N A τ j)) (p : Ends),
      NearPair (t + Local.Lattice.center i) p (3/2*(M*Real.log N*Tangent.Radii.radius N A τ j)) →
      let S := board.room.self_of_nhds.safe (level (F.pinned r₀) N τ j)
      Capped ((board.savedLaw hj t i).restrict (S ×ˢ S)) 128 (reportDelta board hj.le hj.le X p)
        (N^(-1/6:ℝ)*H) ∧
        Capped ((board.savedLaw hj t i).restrict (S ×ˢ S)) 2 (reportDelta board hj.le hj.le X p)
          (N^(-64:ℝ)*H) := by
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 (shape_switch_ready W φ ψ m B)
  obtain ⟨A₁,h₁'⟩ := eventually_atTop.1 (relay_outage q B τ Ω)
  filter_upwards [relay_pairing a hM hM' hτ c Ω,relay_merge,precision_gain,relay_discount b.pos o hsize,
    eventually_ge_atTop A₀,eventually_ge_atTop A₁,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (200*Real.pi),eventually_ge_atTop (1/β),eventually_ge_atTop b.C,
    eventually_ge_atTop (2*(max φ.radius ψ.radius)),eventually_ge_atTop m.d.φ.radius,
    eventually_ge_atTop m.dependency,eventually_ge_atTop (Real.exp 2 * (8*(2+1+B+1))),
    eventually_ge_atTop (15*M),Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop ((2+2*(max φ.radius ψ.radius)+2*m.d.φ.radius)/M)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (b.C/M))]
    with N late total gain discount hn₀ hn₁ hn hπ hβ hC hφ hm ha hB hm' hwidth hL A C J w F r₀ board
      hd hs hw h j hj X H hH hscale hact hwin htest hprev D c' hfp t u p hp S
  have hn' := board.fit.low
  have hA := hn.trans hn'
  have hr := h₀' A (hn₀.trans hn') F r₀
  have hbad := h₁' A (hn₁.trans hn') board h hj hact (t + Local.Lattice.center u)
  have he := board.saved_prefix hj t u
  have hu := (div_le_iff₀' hM').mp hwidth
  have hu' := (div_le_iff₀' hM').mp hL
  have hgap : 15*(M*Real.log N) ≤ A^3 := by
    rw [←mul_assoc]
    have hx : Real.log N ≤ A := by linarith only [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hn),hn']
    exact (mul_le_mul (hm'.trans hn') hx (Real.log_nonneg hn) (F.pinned r₀).pos.le).trans
      ((sq A).symm.trans_le (pow_le_pow_right₀ hA (by decide)))
  have hb' := (hB.trans hn').trans (le_self_pow₀ hA (by decide : (2:ℕ) ≠ 0))
  by_cases hj' : j ≤ pdepth τ 32
  · have hm₀ := (board.relay_face_price hr (hπ.trans hn') hj.le).2.1
    have hh := relay_low b ho hb hH hj (hwin hj') (hC.trans hn') hm₀
      hd hs h hw hu hgap hb' (hφ.trans hn') (hm.trans hn') (ha.trans hn')
      (t+Local.Lattice.center u) he p hp hu' hbad
    obtain ⟨hf,hg⟩ := discount hn' board.fit.high hH.le (board.site hj.le).positive
    have hh' : N^(-80:ℝ)*H ≤ 2*(N^(-1/5:ℝ)*H) := by
      have hxy := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn
        (by norm_num : (-80:ℝ) ≤ -1/5)) hH.le
      linarith only [hxy,show 0 ≤ N^(-80:ℝ)*H by have := zero_lt_one.trans_le hn;positivity]
    have hg₁ := hh.mono ((add_le_add hf
      (mul_le_mul_of_nonneg_left (hg.trans hh') zero_le_two)).trans (total hH.le))
    have hz := board.room.self_of_nhds.safe_meas ((F.pinned r₀).scheduled board.fit board.small hj.le).bound
    have hu₁ : 2*(ν₀).real (S \ S) ≤ Real.exp (-A/80) := by
      simp only [Set.diff_self, measureReal_empty, mul_zero]; positivity
    exact ⟨hg₁,(precision_on_quiet he.left he.right hz hz hu₁
      (hh.mono (add_le_add hf (mul_le_mul_of_nonneg_left hg zero_le_two))) hg₁).mono
        (gain hn' hH.le)⟩
  have hl := lt_of_not_ge hj'
  cases j with
  | zero => omega
  | succ k =>
    obtain ⟨i,hik,hilo,hix,hxi,hbefore,hroom⟩ := board.latest_relay h hj hl
    have hflags := hprev rfl hj.le
    let x := t+Local.Lattice.center u
    have htrack : RelayTrack board i (k+1) X (board.savedLaw hj t u) x H c := by
      refine ⟨hd,hs,⟨C,h⟩,⟨J,hw⟩,hscale,hr,?_,hu,hgap,hb',hφ.trans hn',
        hm.trans hn',ha.trans hn',he,hbefore,hroom.trans ?_⟩
      · exact (hβ.trans hn').trans (by linarith only [Real.add_one_le_exp A])
      exact mul_le_mul_of_nonneg_right
        (by linarith only [hu,show 0 ≤ max φ.radius ψ.radius from φ.radius_nonneg.trans (le_max_left _ _),m.d.φ.radius_nonneg]) (board.fit.pos hj.le).le
    have hd₀ := late board hj hl hH i hilo hik.le hix htrack htest hflags p hp
    have hsub : board.relayCalm (k+1) x ⊆ board.shelter i (k+1) x := by
      unfold relayCalm nearFace
      rw [if_neg hj']
      intro z hz
      have hh := (hik.le.trans (Nat.le_succ k)).trans hj.le
      exact ⟨hz.1,board.shelter_rest (i:=k+1-(pdepth τ 32+1)) (j:=k+1) (k:=k+1)
        hz (board.level_le hh hilo h) le_rfl (by rw [dist_self,add_zero])⟩
    have hbad' := (mul_le_mul_of_nonneg_left (measureReal_mono
      (show S \ board.shelter i (k+1) x ⊆ S \ board.relayCalm (k+1) x from
        fun z hz => ⟨hz.1,fun hs => hz.2 (hsub hs)⟩))
      zero_le_two).trans hbad
    have hh := coupled_reports board hj t u p hl hik hilo hxi hfp hn hH.le hbad' hd₀
    have hplus := hh.mono (total hH.le)
    refine ⟨hplus,(precision_on_quiet he.left he.right
      (board.room.self_of_nhds.safe_meas ((F.pinned r₀).scheduled board.fit board.small hj.le).bound)
      (board.shelter_meas i hj.le (t+Local.Lattice.center u)) hbad' hd₀ hplus).mono ?_⟩
    exact le_trans (add_le_add (le_add_of_nonneg_right
      (show 0 ≤ 2*(N^(-80:ℝ)*H) by have := zero_lt_one.trans_le hn; positivity)) le_rfl)
      (gain hn' hH.le)


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end
