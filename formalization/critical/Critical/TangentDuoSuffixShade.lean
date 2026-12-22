import Critical.TangentDuoSuffixOrdinary
import Critical.TransitArcTurnWindows
import Critical.TransitArcLoopTiles

/-! The two heat factors in the Fourier test recover every mode of
the mean. The bound is uniform up to the final shortened arc. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}



open Shield.Alarm.Mass.Force
namespace Projection
variable {x : ℝ} (k : Grid 4)
local notation "w" => Real.exp x
local notation "Edge" => UnitTorus × UnitTorus


local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {V D' : Z → UnitTorusOperator} {H : RealAxis.HeatSymbol} [IsProbabilityMeasure μ]
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))

private def fadeOrder : Fin 1 × Bool ≃ Fin 2 where
  toFun p := if p.2 then 1 else 0
  invFun j := (0,if j = 0 then false else true)
  left_inv := by
    rintro ⟨i,b⟩
    fin_cases i
    cases b <;> rfl
  right_inv := by intro j; fin_cases j <;> rfl



open Tangent.Cubic.Warm (shade)

theorem all_bound (h : Inputs V D' H x) :
    shade (radiusTime x) k ^ 2 * |mode μ V k| ≤
      ∫ z, ‖tensor (I:=Fin 1) μ V x z‖ := by
  let c := shade (radiusTime x) k ^ 2
  have hc : 0 ≤ c := sq_nonneg _
  have hscale : c * Real.exp (rate k * radiusTime x) = 1 := by
    unfold c shade Tangent.Cubic.Warm.leg rate
    rw [←pow_mul,←Real.exp_nat_mul,←Real.exp_add]
    change Real.exp (↑(2*2:ℕ)*(-(radiusTime x/32)*squareSum (periodicFrequency 1 k)) + squareSum (periodicFrequency 1 k)/8*radiusTime x)=1
    rw [←Real.exp_zero]
    congr 1
    push_cast
    ring
  rw [observed k h]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hc).trans ?_
  rw [← Real.norm_of_nonneg hc, ← Complex.norm_real, ← norm_mul, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  let F := MeasurableEquiv.piCongrLeft (fun _ : Fin 1 × Bool => UnitTorus) fadeOrder.symm
  let D := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => UnitTorus)
  have he := volume_measurePreserving_piCongrLeft (fun _ : Fin 1 × Bool => UnitTorus) fadeOrder.symm
  have hd : MeasurePreserving D volume ρ :=
    measurePreserving_piFinTwo (fun _ : Fin 2 => (volume : Measure UnitTorus))
  have hi : MeasurePreserving (D.symm.trans F) ρ volume := he.comp (hd.symm D)
  rw [← hi.integral_comp']
  apply integral_congr_ae
  filter_upwards with p
  have hd' : D.symm.trans F p = ends p := by
    funext ⟨i,b⟩
    fin_cases i
    cases b <;> rfl
  simp only [Function.comp_apply,mean_eq,hd']

  rw [←mul_assoc,read,←mul_assoc,←Complex.ofReal_mul,hscale,Complex.ofReal_one,one_mul,
    norm_mul,wave,norm_mul,Complex.norm_conj,norm_unitTorusOperatorModeFn,
    norm_unitTorusOperatorModeFn,one_mul,one_mul]

end Projection

end Critical.TwoLoop.Physical

namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 710000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}


open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}


variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))


open TwoLoop.Physical.Projection
variable {b : Visit (law P : Measure (Space Ω)) scope}


open TwoLoop.Physical TwoLoop.Return.Difference
variable {r : b.Retained} {j : ℕ} {t : ℝ}



open Tangent.Cubic.Feed (Low meanSize)


open Tangent.Cubic.Warm (shade)
open Tangent.Origin (root)

theorem PeelControl.shade_course (h : PeelControl W φ q m L B J rates e) :
    ∀ᶠ N in atTop, ∀ {a : Course (Space Ω) m}, N ≤ a.i.length →
      ObservedRecord W φ q m L B J rates a (a.r.k-1) →
      ∀ j < a.r.k, ∀ t ∈ a.r.arc j, ∀ k,
      radiusTime t*shade (radiusTime t) k ^ 2 *
        |∫ z, obs k (courseField a j t z) ∂supply P| ≤ 1/(root N)^91 := by
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp (h 1 one_pos)
  filter_upwards [eventually_ge_atTop Q, Tangent.Origin.grows.eventually
    (eventually_ge_atTop 64),eventually_ge_atTop (1:ℝ)] with N hN h₀ hn a hl ha j hj t ht k
  have hi : a.r.k - 1 < a.r.k := by omega
  let b : Visit (law P : Measure (Space Ω)) (fun _ : Course (Space Ω) m => True) :=
    ⟨a,trivial,a.r.k-1,hi,(a.r.tiles _).label 0,fun j hj => (ha.2.1 j hj).safe⟩
  let r := full b
  have hj' : j ≤ b.j := by change j ≤ a.r.k-1; omega
  have hx := full_arc (b:=b) hj' ht
  have h₂ := ha.2.2
  have hm := (hQ a.i.length (hN.trans hl) a rfl ha.1 j hj.le t ht
    ⟨fun i hi => h₂ i (by omega),fun y hy _ => h₂ j (by omega) y hy,
      (h₂ j (by omega) t ht).le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩
    (fun i hi => ha.2.1 i (hi.trans_le hj'))).1.first
  have ho := ha.1.origin
  have hfield : courseField a j t = r.field j t := track_field r ho hj' hx
  rw [hfield] at hm
  rw [hfield,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (all_bound (μ:=μ₀) k (r.mean_inputs ho hj' hx))
    (Alarm.Mass.pos t).le).trans (hm.trans ?_)
  have hp := zero_lt_one.trans_le hn
  have h₃ : 1 ≤ N ^ (1/16:ℝ) := Real.one_le_rpow hn (by norm_num)
  have hc : (N^(1/16:ℝ))^16 ≤ a.i.length := by
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
    exact hl
  have hg : 0 ≤ coupling a.i.strength a.i.ε :=
    (div_pos a.i.coupling_pos (Real.sqrt_pos.mpr a.i.length_pos)).le
  refine (first_power h₃ hg (low_magnitude (b:=b) ha h₃ hc)).trans ?_
  have h₄ : 0 < root N := by linarith only [h₀]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ (root N)^91)).trans ?_
  rw [←pow_succ']
  unfold root
  rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_mul_natCast hp.le]
  exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)

end Critical.Shield.Method

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSuffixShadeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}


open Tangent.Origin Tangent.Radii
variable {g : Gauge W φ m B M}

open Tangent
local notation "Bloc" => Tangent.Match.Velocity Lifts.MatrixData

namespace Room


open Cubic.Feed (Low meanSize)
variable {rates : Contact.Rates} {tail : TailRange}


def AllModes (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) :=
  ∀ {M θ : ℝ} {g : Gauge W φ m B M} {x : State} {u : ℝ},
    Fit N M θ → MeanPath.Interior (g.sample x) P R u → Trajectory.Body.Safe β J M x →
    ∀ (h : g.Room (-M,x,0)) (s₀ : ℝ) (X : Bloc) {j : ℕ}, j < g.grid.k →
    ∀ {t : ℝ}, t ∈ g.grid.arc j → ∀ k,
      radiusTime t*Cubic.Warm.shade (radiusTime t) k ^ 2 *
        ‖Cubic.Feed.Z law₀ (h.records s₀ X j t) k‖ ≤ 1/(Tangent.Origin.root N)^91

theorem shade_modes (hc : PeelControl W φ q m 2 B J rates tail)
    (hr : 5*R ≤ rates.height φ β J) :
    ∀ᶠ N in atTop, AllModes W φ m B J R N := by
  filter_upwards [hc.shade_course] with N he M θ g x u p hi hx h s₀ X j hlt t ht k
  obtain ⟨h₀,h₁⟩ := g.mesh_indices x
  have hj' : j < (g.sample x).r.k := hlt.trans_eq h₀
  have ht' : t ∈ (g.sample x).r.arc j := by
    change t ∈ (g.mesh x).arc j
    unfold Mesh.arc Mesh.logPoint
    rwa [← h₀,← h₁]
  have ho : ObservedRecord W φ q m 2 B J rates (g.sample x) ((g.sample x).r.k-1) := by
    refine ⟨g.valid hx,fun l hl => hi.trusted l (hl.trans_le (Nat.sub_le _ _)),?_⟩
    intro l hl z hz
    exact (hi.bound l ((Nat.le_of_lt_succ hl).trans (Nat.sub_le _ _)) z hz).trans_le
      (mul_le_mul_of_nonneg_right hr (g.sample x).i.variance_pos.le)
  rw [h.ordinary_observed s₀ X hlt.le ht k,Complex.norm_real,Real.norm_eq_abs]
  exact he (a:=g.sample x) (by rw [g.at_length];exact p.low) ho j hj' t ht' k

open Alarm.OffBall Alarm.OffBall.Collar Alarm.OffBall.Source Alarm.OffBall.Source.Scan
open Outer.Modulation Outer Outer.Residual Tangent.Even

theorem all_modes
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (hb : 0 < B) (b : Family m) (hT : TalentiSharpSobolev4) (R : ℝ) :
    ∀ᶠ J in atTop, ∀ᶠ N in atTop, AllModes W φ m B J R N ∧ WholeModes W φ m B J R N := by
  obtain ⟨D,_,h⟩ := uniform_pair_step W φ m 2 b.profiles b.moving hb
  filter_upwards [large_height φ (rateAt D) q.beta (5*R/4)] with J hJ
  obtain ⟨c,hc,he⟩ := PointCut.complete_from W φ m 2 B J (rateAt D)
    b.profiles b.moving hT zero_lt_one
  let e : TailRange := ⟨1,1,c,zero_lt_one,zero_lt_one,hc⟩
  have hu : e.z ≤ 1 := le_rfl
  obtain ⟨_,_,hs⟩ := PointCut.small_from W φ m 2 B J e b.profiles b.moving
    (by norm_num) hb hu zero_lt_one
  obtain ⟨_,hp⟩ := he e hu le_rfl (hs _)
  have ht := PointCut.control_from (MeanPath.first W φ m 2 J _ b.profiles b.moving hb hu)
    hp (h J _ e (le_max_right _ _) hu)
  have hr : 5*R ≤ (rateAt D).height φ β J := by linarith only [hJ]
  exact (shade_modes ht hr).and (whole_modes ht b hr)

end Room
end Gauge
end Critical.Shield.Method.Vary
