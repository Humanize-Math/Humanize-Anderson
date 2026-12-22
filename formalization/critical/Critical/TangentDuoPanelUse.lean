import Critical.TangentDuoPanelCell
import Critical.TangentDuoPanelWatch
import Critical.TangentDuoEnergy
import Critical.TangentDuoPanelBound
import Critical.TangentDuoPaid
import Critical.AnnulusFrozenPieces

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance routePanelPriceUseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}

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


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}



variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance routePanelPriceUseSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance routePanelPriceUseBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}



open Tangent.Match
variable {E : Set (ℕ → Ω)} {D χ u₀ : ℝ} {n o : ℕ}

local notation "Z₀" => ℕ → Ω
variable {f r : ℕ}

local notation "Rₗ" => m.dependency*(⌊A⌋₊:ℝ)*Real.sqrt (s.grid.t (l+1))

variable {d : ℕ}

theorem panel_delta_cap
    (hl : l < s.grid.k) (hh : b.PanelWide (j+1) X v a H c)
    (hk : b.PanelWide k X v a H c)
    (hp : RateProbes s K) (hm : sensorCost q K ≤ Real.exp A)
    (x : UnitTorus) :
    Even.Capped ν₀ 256 (fun z => b.panelMove j k l X a z x)
      (Real.exp ((c+2)*A)*H) := by
  have hn := (norm_nonneg v).trans hh.1
  have hu := (hh.2 l hl.le).sub (hk.2 l hl.le) (by decide)
  refine Even.Capped.mono (hu.weighted (Real.exp_pos A).le ?_) ?_
  · filter_upwards with z
    let V := b.earlierJet (j+1) X v a l z - b.earlierJet k X v a l z
    have h₁ : ‖kinetic (0:Input).2.1‖*s.reserve ≤ ‖V‖ := by
      change ‖(0:MatrixData)‖*s.reserve ≤ _
      simp
    rw [←b.panel_move_eq j k l X v a,Room.frozenCurrent,one_mul,norm_norm]
    exact (h.frozen_kinetic_sensor hl z (v:=0) (D:=V) hp h₁ le_rfl x).trans
      (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (sensorCost_nn _ _)
        (s.grid.unit _ hl)).trans hm) (norm_nonneg _))
  have h₁ : 4 ≤ Real.exp A := by linarith only [s.large,Real.add_one_le_exp A]
  rw [show (c+2)*A = A+(A+c*A) by ring,Real.exp_add,Real.exp_add,
    mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_right h₁ hn]

theorem panel_move_pieces
    (hd : DecisionJets W φ m B) (hk : k ≤ j+1) (hl : l ∈ b.faces j)
    (hn : 1 ≤ (⌊A⌋₊:ℝ)) (hD : 0 ≤ D)
    (hr : b.TerminalRadii (j+1) k l d (Rₗ)) (hp : RateProbes s K)
    (hm : sensorCost q K ≤ Real.exp A) (hh : b.PanelWide (j+1) X v a H c)
    (hk₁ : b.PanelWide k X v a H c)
    {G : Set (ℕ → Ω)} (hG : MeasurableSet G)
    (hsmall : (ν₀).real G ≤ Real.exp (-256*((c+11)*A)))
    (hs : ∀ᵐ z ∂ν₀, z ∉ G → z ∈ h.frozenSafe ((level) (j+1)) →
      h.SensorBound (π₁) ((level) (j+1)) D z hp)
    (hE : MeasurableSet E)
    (hH : 0 ≤ H) (hfee : 2*Real.exp (-9*A) ≤ (A^(36+o))⁻¹)
    (hpay : ∀ x, Pieces W (Real.sqrt (s.grid.t (l+1))/A^20) 128
      (fun z => D * (|a| * b.hitSum (j+1) X k d x z))
      (A^r*H) (Real.exp (u₀*A)*H) (Real.exp (-9*A)*H)) :
    frozenHistory s l r o u₀ H ((ν₀).restrict (h.safe ((level) (j+1)))) E
      (b.panelMove j k l X a) := by
  have h₀ := (s.flat_shot b.grid (j+1)).bound
  have hℓ := (Finset.mem_Ico.mp hl).2
  have hl' : l < s.grid.k := hℓ.trans_le h₀
  let S := h.safe ((level) (j+1)) \ E
  have hS : MeasurableSet S := (h.safe_meas h₀).diff hE
  let T z := b.earlierJet (j+1) X v a l z - b.earlierJet k X v a l z
  have hT : AEStronglyMeasurable T ((ν₀).restrict (h.safe l)) :=
    (b.sensor_measured l hl'.le (j+1) X v a).sub (b.sensor_measured l hl'.le k X v a)
  let V := hT.mk T
  have hV : ∀ᵐ z ∂ν₀, z ∈ h.safe l → T z = V z :=
    (ae_restrict_iff' (h.safe_meas hl'.le)).mp hT.ae_eq_mk
  let F (z : ℕ → Ω) (x : UnitTorus) :=
    if z ∈ S then ‖h.frozenVectorRate l z 0 (V z) x‖ else 0
  have hf : Measurable (Function.uncurry F) := by
    exact Measurable.ite (hS.preimage measurable_fst)
      (h.frozen_vector_joint hl' 0 hT.stronglyMeasurable_mk).norm measurable_const
  have hF : ∀ᵐ z ∂ν₀, z ∈ S → ∀ x, F z x = b.panelMove j k l X a z x := by
    filter_upwards [hV] with z hz hS' x
    have hv := hz (Shot.later_safe h hℓ.le hS'.1)
    change T z = V z at hv
    unfold F
    rw [←b.panel_move_eq j k l X v a, Room.frozenCurrent, one_mul,if_pos hS',←hv]
  refine ⟨F,⟨hf,fun z x => by unfold F;split;exact norm_nonneg _;exact le_rfl,?_,?_⟩,?_⟩
  · intro z
    refine ⟨sensorCost q K*s.grid.t (l+1)*‖V z‖,fun x => ?_⟩
    unfold F
    split
    · refine h.frozen_kinetic_sensor hl' z hp ?_ le_rfl x
      change ‖(0:MatrixData)‖*s.reserve ≤ _
      simp
    exact mul_nonneg (mul_nonneg (sensorCost_nn _ _) (s.grid.pos _).le) (norm_nonneg _)
  · intro x
    obtain ⟨Y,hY,hy⟩ := b.panel_delta_cap hl' hh hk₁ hp hm x
    have hR := ((hY.short G hsmall).indicator hG).norm
    obtain ⟨Λ,m',π,U,R,hU,hZ,hraw,h₁,h₂,h₃,h₄⟩ := hpay x
    refine ⟨Λ,m',π,U,fun z => R z + ‖G.indicator Y z‖,hU,hZ,hraw,h₁,h₂,
      (h₃.add hR (by decide)).mono ?_,?_⟩
    · rw [mul_right_comm _ H,←Real.exp_add,show (c+2)*A + -((c+11)*A) = -9*A by ring,
        ←add_mul,←two_mul]
      exact mul_le_mul_of_nonneg_right hfee hH
    filter_upwards [b.panel_move_local hd X a hk hl' hn hp hD hr x,hF,hs,hy,h₄]
      with z hlocal he hz hY hcost
    rw [←add_assoc]
    refine le_trans ?_ (add_le_add hcost le_rfl)
    by_cases hsz : z ∈ S
    · rw [he hsz x]
      by_cases hg : z ∈ G
      · rw [indicator_of_mem hg]
        exact hY.trans ((le_abs_self _).trans (le_add_of_nonneg_left (norm_nonneg _)))
      have ht : z ∈ h.frozenSafe ((level) (j+1)) := by rw [(hd h h₀).2.1]; exact hsz.1
      have hb := h.frozenSafe_good ht
      have hl₀ : h.frozenGood l z := ⟨hb.1,fun j hj => hb.2 j (hj.trans hℓ)⟩
      have hd' := hlocal hl₀ (hz hg ht l hℓ hl' x)
      unfold panelMove at hd' ⊢
      rw [norm_norm]
      exact hd'.trans ((le_abs_self _).trans (le_add_of_nonneg_right (norm_nonneg _)))
    rw [show F z x = 0 from if_neg hsz,norm_zero]
    exact add_nonneg (norm_nonneg _) (norm_nonneg _)
  filter_upwards [ae_restrict_of_ae hF,ae_restrict_mem (h.safe_meas h₀)] with z hz hsafe hn x
  exact (hz ⟨hsafe,hn⟩ x).ge

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance routePanelScaleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}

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


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}



variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance routePanelScaleSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance routePanelScaleBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}



open Tangent.Match
variable {E : Set (ℕ → Ω)} {D χ u₀ : ℝ} {n o : ℕ}

local notation "Z₀" => ℕ → Ω
variable {f r : ℕ}

local notation "Rₗ" => m.dependency*(⌊A⌋₊:ℝ)*Real.sqrt (s.grid.t (l+1))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem panel_radii (hw : A ≤ -w.1) (hj : j < b.grid.part.count)
    (hl : l ∈ b.faces j) (hi : i < l) (ht : s.grid.t (l+1) ≤ A^o*s.grid.t (i+1))
    (hθ : θ ≤ 1) (hA : 1 ≤ Real.log A) (hφ : 4*φ.radius ≤ A)
    (hm : 2*m.d.φ.radius ≤ A) (hdep : m.dependency ≤ A) (ha : 24 ≤ A) :
    b.TerminalRadii (j+1) (b.panelIndex j i) l (o+2+3) (Rₗ) := by
  let d := o+2
  have he := b.panel_index_span hj hl hi ht hθ hA
  have hℓ : l+1 ≤ s.grid.k := (Finset.mem_Ico.mp hl).2.trans_le (s.flat_shot b.grid (j+1)).bound
  have hg := b.terminal_radii (k:=j+1) (i:=b.panelIndex j i) hw (Nat.le_of_succ_le hℓ)
    (s.grid.arc_right l) hφ hm hdep ha (d:=d) he
  refine ⟨hg.grid,hg.width,?_⟩
  intro a hu _
  have hx : Real.sqrt (s.grid.t (l+1)) ≤ A^d * Real.exp (b.grid.atTime a) := by
    have hh := Real.exp_le_exp.mpr (he.trans (add_le_add (b.grid.ordered hu) le_rfl))
    rw [Mesh.logPoint,min_eq_left hℓ,Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _)),
      Real.exp_add,Real.exp_nat_mul,Real.exp_log s.pos,mul_comm] at hh
    exact hh
  have hc : Real.exp (b.grid.atTime a)/2 ≤ (b.grid.cells a:ℝ)⁻¹ :=
    (ceil_radius ((b.grid.interval a).2.trans (by nlinarith only [mul_pos q.beta s.pos]))).1
  have hu' : m.dependency*(⌊A⌋₊:ℝ) ≤ A^2 := by
    rw [sq]
    exact mul_le_mul hdep (Nat.floor_le s.pos.le) (Nat.cast_nonneg _) s.pos.le
  refine (mul_le_mul hu' hx (Real.sqrt_nonneg _) (sq_nonneg _)).trans ?_
  rw [div_eq_mul_inv _ (b.grid.cells a:ℝ),← mul_assoc]
  have h₃ : A^2*A^d*2 ≤ A^(d+3)/2 := by
    have hh := s.pos
    rw [pow_add A d 3,le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    linarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ A^2*A^d by positivity),
      (show 0 ≤ A^2*A^d by positivity)]
  change _ ≤ A^(d+3)/2 * _
  have hh := s.pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity))
  linarith only [mul_le_mul_of_nonneg_right h₃ (Real.exp_pos (b.grid.atTime a)).le]

open Spatial

theorem panel_event (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hc : Alarm.OffBall.Clipping W φ (64*(plateDepth (frozenExponent q m.H K)).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hd : DecisionJets W φ m B)
    (hK : Gauge.sensorWidth W φ m B K ≤ m.C) (hloc : ∀ᶠ u in 𝓝[>] (0:ℝ), m.Localized u 1 K) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {η : ℝ}, 0 < η →
      ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
        {h : s.Room (-A,x,0)} {θ D₀ : ℝ} (b : FlatBoard h θ D₀),
        Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
        ∀ {l j}, l ∈ b.faces j →
        ∃ E, MeasurableSet E ∧
          (ν₀).real E ≤ Real.exp (-256*((frozenExponent q m.H K+11)*A)) ∧
          ∃ hp : RateProbes s K,
          ∀ᵐ z ∂ν₀, z ∉ E → z ∈ h.frozenSafe (s.grid.firstFace (b.grid.atTime (j+1))) →
            h.SensorBound (coord (s.grid.firstFace (-β*A)+1))
              (s.grid.firstFace (b.grid.atTime (j+1))) (Real.exp (η*A)) z hp := by
  have hs := panel_sensors W φ q hB m.H zero_lt_one K (m:=m)
    rfl hK hloc family (ζ₀:=plateDepth (frozenExponent q m.H K)) hc hT hh hδ hβ
  filter_upwards [hs] with R hs
  filter_upwards [hs] with J hs
  intro η hη
  filter_upwards [hs hη] with A ha s x h θ D₀ b hx hr l j hl
  have he := (s.flat_shot b.grid (j+1)).bound
  obtain ⟨E,hE,hp,hK,hz⟩ := ha h he hx (b.panel_interior hl) (hd h he).1 hr
  refine ⟨E,hE,hp.trans (Real.exp_le_exp.mpr ?_),hK,hz _ (coord_le _)⟩
  have h₁ := (plateDepth (frozenExponent q m.H K)).property
  have h₂ : 256*(frozenExponent q m.H K + 12) ≤ (plateDepth (frozenExponent q m.H K)).val :=
    le_max_right _ _
  linarith only [mul_le_mul_of_nonneg_right h₁ s.pos.le,
    mul_le_mul_of_nonneg_right h₂ s.pos.le,s.pos]

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance panelGatedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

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


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}



variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


open Board Even Even.Pieces
local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h
local instance panelGatedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance panelGatedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
variable {k i D o : ℕ} {H : ℝ}


variable {ρ a₁ a₂ r₁ δ : ℝ}

/-- The geometry distinguishes entries readable in one ball from those
whose calibration must be charged using a preceding time. -/
theorem panel_gated (k : ℕ) (X : Column) (i : ℕ) (x : UnitTorus)
    (hA : Price A (D+1) 16) (hr : 1 ≤ θ*Real.log A)
    (hp : ∀ j < k, 1/(4*A) ≤ |(s.flat_shot b.grid j).denominator h|)
    (h₁ : 0 ≤ a₁) (h₂ : Real.exp (10*A) ≤ a₂) (hrd : 0 ≤ r₁+δ)
    (hb : ∀ j ∈ Set.Ico i k, ∀ t, Bound ν₀ 128 ((b.terminalWalk X k j).read t) a₁)
    (hv : ∀ t, ∀ e ∈ b.batch k i, b.hits D x t e ≠ 0 → ρ < ((pairs₀) k).radius e.1 →
      Allowance W ρ 128 (fun z => b.terminalReading e.1.1.1 X (place e.1 t) z /
          Shot.factor A (r₀) w.2.1.2.1 X) a₁ a₂ r₁ δ) :
    Allowance W ρ 128 (b.hitSum k X i D x) (A^(4*D+19)*a₁) (A^(4*D+19)*a₂)
      (A^(4*D+19)*(r₁+δ) + Real.exp (-16*A)) (Real.exp (-16*A)) := by
  let V := b.terminalMotion k X
  let G := FlatTape.sampleRows b.grid (b.terminalWalk X k)
  have h₄ : 4 ≤ A := by linarith only [s.large]
  have hc := b.hit_weight hr hp i D x
  have he := gated_cells (W:=W) (ρ:=ρ) (h.channels (last)) G ((pairs₀) k)
    (b.batch k i) (Finset.filter_subset _ _) (b.hits D x) (b.hits_meas D x)
    (V.offset : Measure UnitTorus) (show 2 ≤ A^2 by nlinarith only [h₄])
    (Real.exp_pos (-(16:ℝ)*A)) h₁ ((Real.exp_pos (10*A)).le.trans h₂) hrd hc (by
      intro t e he hx
      have hi := Finset.mem_filter.mp he
      have hj := (FlatTape.pair_before b.grid b.ready h k e hi.1).1
      rcases le_or_gt (((pairs₀) k).radius e.1) ρ with hl|hl
      · have hm : Measurable (G.G e.1 t) := (G.measured e.1).comp measurable_prodMk_left
        have hu : Bound ν₀ 256 (G.G e.1 t) a₂ :=
          (Bound.constant (μ:=ν₀) (p:=256) (x:=Real.exp (10*A))
            ((Real.norm_of_nonneg (Real.exp_pos _).le).le.trans h₂)).major hm.aestronglyMeasurable
            (.of_forall fun z => by
              rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
              exact G.bound e.1 t z)
        exact small_cell _ G ((pairs₀) k) e.1 t hl (hb _ ⟨hi.2,hj⟩ (place e.1 t)) hu hrd
      refine recurrent_cell _ G ((pairs₀) k) e.1 t ((hv t e he hx hl).major ?_)
      filter_upwards [b.terminal_row_formula X hj] with z hz
      change ‖(b.terminalWalk X k e.1.1.1).read (place e.1 t) z‖ ≤ _
      rw [hz (place e.1 t)]
      by_cases hg : z ∈ b.good
      · rw [indicator_of_mem hg, Real.norm_eq_abs, Real.norm_eq_abs]
        exact Shot.trim_self _ _
      rw [indicator_of_not_mem hg,norm_zero]
      exact norm_nonneg _)
  have hg := he.mono (pair_price h₄ h₁ (4*(D+1)+11))
    (pair_price h₄ ((Real.exp_pos _).le.trans h₂) (4*(D+1)+11)) (hA hrd) le_rfl
  rw [show 4*(D+1)+11+4 = 4*D+19 by omega] at hg
  exact hg

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem gate_error {a H D U : ℝ} (hA : 4 ≤ A) (ha : 0 ≤ a) (hh : a ≤ H)
    (hD' : D ≤ Real.exp A)
    (hU : 0 ≤ U) (hU' : U ≤ Real.exp A) :
    D * (a * ((U * (Real.exp (-16*A) + Real.exp (-16*A)) + Real.exp (-16*A))
      + Real.exp (-16*A))) ≤ Real.exp (-9*A) * H := by
  have he : 1 ≤ Real.exp A := Real.one_le_exp_iff.mpr (by linarith)
  have he' : 4 ≤ Real.exp (5*A) := by linarith only [hA,Real.add_one_le_exp (5*A)]
  have he'' := mul_le_mul_of_nonneg_right he (Real.exp_pos (-16*A)).le
  have h₀ : 0 ≤ H := ha.trans hh
  have h₁ : U * (Real.exp (-16*A) + Real.exp (-16*A)) + Real.exp (-16*A)
      + Real.exp (-16*A) ≤ Real.exp (5*A) * (Real.exp A * Real.exp (-16*A)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he' (by positivity))
    linarith only [he'',mul_le_mul_of_nonneg_right hU' (Real.exp_pos (-16*A)).le]
  refine (mul_le_mul hD' (mul_le_mul hh h₁ (by positivity) h₀) (by positivity)
    (Real.exp_pos _).le).trans_eq ?_
  rw [←Real.exp_add,←Real.exp_add,mul_comm H,←mul_assoc,←Real.exp_add]
  ring_nf

theorem panel_hits (k : ℕ) (X : Column) (i : ℕ) (x : UnitTorus) {r : ℕ} {u₀ a C F : ℝ}
    (hA : Price A (D+1) 16) (hr : 1 ≤ θ*Real.log A)
    (hp : ∀ j < k, 1/(4*A) ≤ |(s.flat_shot b.grid j).denominator h|)
    (he : a = Shot.factor A (r₀) w.2.1.2.1 X) (hh : a ≤ H)
    (hu : 24 ≤ u₀) (hC : 0 ≤ C) (hC' : C ≤ Real.exp A)
    (hw : A^(4*D+19) ≤ Real.exp A) (hF : 0 ≤ F) (hF' : C * (A^(4*D+19) * F) ≤ A^r * H)
    (hq : ∀ j ∈ Set.Ico i k, ∀ t, Bound ((ν₀).restrict (h.safe ((level) j)))
      128 (b.terminalReading j X t) F)
    (hv : ∀ t, ∀ e ∈ b.batch k i, b.hits D x t e ≠ 0 → ρ < ((pairs₀) k).radius e.1 →
      Allowance W ρ 128 (fun z => b.terminalReading e.1.1.1 X (place e.1 t) z / a)
        (F/a) (Real.exp ((u₀-14)*A)) (Real.exp (-16*A)) (Real.exp (-16*A))) :
    Pieces W ρ 128 (fun z => C * (|a| * b.hitSum k X i D x z))
      (A^r*H) (Real.exp (u₀*A)*H) (Real.exp (-9*A)*H) := by
  subst a
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  have hc : 0 < c := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have h₄ : 4 ≤ A := by linarith only [s.large]
  have ha := s.pos
  have ht (j : ℕ) (hj : j ∈ Set.Ico i k) (t : UnitTorus) :
      Bound ν₀ 128 ((b.terminalWalk X k j).read t) (F/c) := by
    have hz := (hq j hj t).indicator (h.safe_meas (s.flat_shot b.grid j).bound)
    have hm : Measurable ((b.terminalWalk X k j).read t) :=
      (b.terminalWalk X k j).measured.comp (measurable_const.prodMk measurable_id)
    refine (hz.weighted (by positivity : 0 ≤ c⁻¹) hm.aestronglyMeasurable ?_).mono
      (le_of_eq (inv_mul_eq_div _ _))
    filter_upwards [b.terminal_row_formula X hj.2] with z hq
    rw [hq t,Real.norm_eq_abs]
    by_cases h' : z ∈ b.good
    · rw [indicator_of_mem h',indicator_of_mem (b.safe j h')]
      refine (Shot.trim_self _ _).trans ?_
      rw [abs_div,abs_of_pos (Shot.factor_pos _ _ _ _),inv_mul_eq_div,Real.norm_eq_abs]
    rw [indicator_of_not_mem h',abs_zero]
    positivity
  have hi : Real.exp (10*A) ≤ Real.exp ((u₀-14)*A) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) ha.le)
  have hres := (((b.panel_gated k X i x hA hr hp (by positivity : 0 ≤ F/c)
    hi (by positivity) ht hv).pieces (by decide)).scale c).scale C
  rw [Real.norm_of_nonneg hc.le,Real.norm_of_nonneg hC] at hres
  rw [abs_of_pos (Shot.factor_pos _ _ _ _)]
  refine hres.mono (le_trans (le_of_eq ?_) hF') ?_ (gate_error h₄ hc.le hh hC'
    (pow_nonneg ha.le _) hw)
  · field_simp
  have hH := hc.le.trans hh
  refine (mul_le_mul hC' (mul_le_mul hh (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le)
    (by positivity) hH) (by positivity) (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,mul_comm H,←mul_assoc,←Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hH

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance routePanelAssetsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}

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


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}



variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance routePanelAssetsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance routePanelAssetsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}



open Tangent.Match
variable {E : Set (ℕ → Ω)} {D χ u₀ : ℝ} {n o : ℕ}

local notation "Z₀" => ℕ → Ω
variable {f r : ℕ}

local notation "Rₗ" => m.dependency*(⌊A⌋₊:ℝ)*Real.sqrt (s.grid.t (l+1))

variable {d : ℕ}


local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h

private theorem panel_fee (hχ : 0 < χ) (r d o : ℕ) :
    ∀ᶠ A : ℝ in atTop,
      A^(4*d+19) ≤ Real.exp A ∧
      2*Real.exp (-9*A) ≤ (A^(36+o))⁻¹ ∧
      Real.exp (offsetGain χ/4*A) *
        (A^(4*d+19)*Real.exp (offsetGain χ/2*A)) ≤ A^(r+offsetDegree χ A) := by
  have hh := offset_pos hχ
  have he (n : ℕ) (u : ℝ) (hu : 0 < u) : ∀ᶠ A in atTop, A^n ≤ Real.exp (u*A) := by
    filter_upwards [(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑n) u hu).eventually
      (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))] with A ha
    rw [Real.rpow_natCast,neg_mul,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),
      one_mul] at ha
    exact ha
  filter_upwards [eventually_gt_atTop (1:ℝ),he (4*d+19) 1 zero_lt_one,
    he (36+o) 8 (by norm_num), he (4*d+19) (offsetGain χ/4) (by positivity)]
      with A ha hd ho hw
  refine ⟨by simpa only [one_mul] using hd,?_,?_⟩
  · rw [←one_div,le_div_iff₀ (by positivity)]
    have hi : 2 ≤ Real.exp A := by linarith only [ha,Real.add_one_le_exp A]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le) ho
      (by positivity) (by positivity)).trans ?_
    rw [←Real.exp_add,←Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by linarith)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,←Real.exp_add,show offsetGain χ/4*A + (offsetGain χ/4*A +
    offsetGain χ/2*A) = offsetGain χ*A by ring]
  exact (degree_range hχ ha).1.trans (pow_le_pow_right₀ ha.le (by omega))

def panelSlot (X : Column) (i : ℕ) (x : UnitTorus) (z : ℕ → Ω) :=
  b.terminalReading i X x z / Shot.factor A (r₀) w.2.1.2.1 X

/-- Only indices contributing a cell larger than the local comparison ball
require a further calculation. The estimate here is for the actual untrimmed
reading, before multiplication by the good-set indicator. -/
def LargeSlots (j l : ℕ) (X : Column) (H χ u₀ : ℝ) : Prop :=
  ∀ k ≤ j, ∀ e ∈ ((pairs₀) (j+1)).active, e.1.1.1.val = k →
    sensorRadius s l < ((pairs₀) (j+1)).radius e.1 →
    ∀ x, Allowance W (sensorRadius s l) 128 (b.panelSlot X k x)
      (Real.exp (offsetGain χ/2*A)*H / Shot.factor A (r₀) w.2.1.2.1 X)
      (Real.exp ((u₀-14)*A)) (Real.exp (-16*A)) (Real.exp (-16*A))

open Spatial
theorem panel_history_of_slots (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hc : Alarm.OffBall.Clipping W φ (64*(plateDepth (frozenExponent q m.H K)).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hd : DecisionJets W φ m B)
    (hK : Gauge.sensorWidth W φ m B K ≤ m.C) (hloc : ∀ᶠ u in 𝓝[>] (0:ℝ), m.Localized u 1 K) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {χ θ : ℝ}, 0 < χ → 0 < θ → θ ≤ 1 →
      ∀ o d r : ℕ, ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
        {h : s.Room (-A,x,0)} {D₀ : ℝ} (b : FlatBoard h θ D₀),
        Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
        ∀ {j}, j < b.grid.part.count →
        (∀ k < j+1, 1/(4*A) ≤ |(s.flat_shot b.grid k).denominator h|) →
        ∀ {X : Column} {v : Input} {a H u₀ : ℝ} {E : Set (ℕ → Ω)},
          a = Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X →
          a ≤ H → 24 ≤ u₀ → MeasurableSet E →
          (∀ k, b.PanelWide k X v a H (frozenExponent q m.H K)) →
          (∀ k ≤ j, ∀ y, Bound ((ν₀).restrict (h.safe (s.grid.firstFace (b.grid.atTime k))))
            128 (b.terminalReading k X y) (Real.exp (offsetGain χ/2*A)*H)) →
          ∀ {l}, l ∈ b.faces j → b.LargeSlots j l X H χ u₀ →
          ∀ {i}, i < l → s.grid.t (l+1) ≤ A^o*s.grid.t (i+1) →
          frozenHistory s l (r+offsetDegree χ A) d u₀ H
            ((ν₀).restrict (h.safe (s.grid.firstFace (b.grid.atTime (j+1))))) E
              (b.panelMove j (b.panelIndex j i) l X a) := by
  filter_upwards [panel_event W φ m hB family K hc hT hh hδ hβ hd hK hloc] with R hr
  filter_upwards [hr] with J hJ
  intro χ θ hχ hθ hθ₁ o d r
  let η := offsetGain χ/4
  let n₀ := o+2+3
  have he : 0 < η := div_pos (offset_pos hχ) (by norm_num)
  filter_upwards [hJ he, panel_fee hχ r n₀ d, eventual_price (n₀+1) 16,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1/θ)),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (sensorCost q K)),
    eventually_ge_atTop (24:ℝ),eventually_ge_atTop (4*φ.radius),
    eventually_ge_atTop (2*m.d.φ.radius),eventually_ge_atTop m.dependency]
    with A hs hfee hprice hlog hsense h₄ hφ hm hdep
  intro s x h D₀ b hx hr j hj hden X v a H u₀ E ha haH hu hE hwide hobs l hl hslots i hi ht
  have hlog' := (div_le_iff₀ hθ).mp hlog
  have hlog'' : 1 ≤ Real.log A := le_trans
    ((le_div_iff₀ hθ).mpr (by simpa only [one_mul] using hθ₁)) hlog
  have h₀ : 0 ≤ a := by rw [ha];exact (Shot.factor_pos _ _ _ _).le
  have hH := h₀.trans haH
  obtain ⟨G,hG,hsmall,hp,hgood⟩ := hs b hx hr hl
  have hr' := b.panel_radii (show A ≤ -(-A,x,(0:State)).1 by simp) hj hl hi ht
    hθ₁ hlog'' hφ hm hdep h₄
  have hk := (b.panel_index_base j i).1.trans (Nat.le_succ _)
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one A,h₄]
  refine b.panel_move_pieces hd hk hl hn (Real.exp_pos (η*A)).le hr' hp hsense (hwide _)
    (hwide _) hG hsmall hgood hE hH hfee.2.1 ?_
  intro y
  have hη : Real.exp (η*A) ≤ Real.exp A := Real.exp_le_exp.mpr
    (mul_le_of_le_one_left s.pos.le (show η ≤ 1 by unfold η;linarith only [offset_le χ]))
  refine b.panel_hits _ X _ y hprice (by rwa [mul_comm]) hden ha haH hu
    (Real.exp_pos _).le hη hfee.1
    (mul_nonneg (Real.exp_pos _).le hH) ?_ (fun _ hk => hobs _ (Nat.le_of_lt_succ hk.2)) ?_
  · rw [←mul_assoc (A^(4*n₀+19)),←mul_assoc]
    exact mul_le_mul_of_nonneg_right hfee.2.2 hH
  intro t e he _ hr
  have he' := (Finset.mem_filter.mp he).1
  have hk' := (FlatTape.pair_before b.grid b.ready h (j+1) e he').1
  subst a
  exact hslots _ (Nat.le_of_lt_succ hk') e he' rfl hr (place e.1 t)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
