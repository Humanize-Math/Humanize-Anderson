import Critical.TangentDuoSuffixShade
import Critical.TransitArcLoopLaw

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 510000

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




open Tangent.Cubic.Feed (plainCost Wide)
open TwoLoop.Physical.Character (rawAngle raw_angle)


private theorem whole_price {A D : ℝ} (ha : 0 ≤ A) (hd : 0 ≤ D) :
    ∀ᶠ N in atTop, ∀ {M : ℝ}, N ≤ M → ∀ {r u : ℝ}, u ≤ r → ∀ t,
      A * (D/M*Real.exp (-(t-u)) + D*tiny M^1017 + D/M*tiny M^249) ≤
        plainCost N r t := by
  let K := A*D
  have hk : 0 ≤ K := mul_nonneg ha hd
  filter_upwards [
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1-48/100)).eventually
      (eventually_ge_atTop K),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 249/512-48/100)).eventually
      (eventually_ge_atTop (2*K)), eventually_ge_atTop (1:ℝ)] with N h₁ h₂ hN M hm r u hu t
  have hn := zero_lt_one.trans_le hN
  have hp := hn.trans_le hm
  let F := 1 / Tangent.Origin.root N^48
  have hf : 0 ≤ F := by unfold F Tangent.Origin.root; positivity
  have hF : F = N^(-(48/100:ℝ)) := by
    unfold F Tangent.Origin.root
    rw [←Real.rpow_mul_natCast hn.le,one_div,←Real.rpow_neg hn.le]
    congr 1
    norm_num
  have hc : K / M ≤ F := by
    refine (div_le_div_of_nonneg_left hk hn hm).trans ((div_le_iff₀ hn).mpr ?_)
    rw [hF,mul_comm]
    exact h₁.trans_eq (by rw [sub_eq_add_neg,Real.rpow_add hn,Real.rpow_one])
  have ht := tiny_pos hp
  have hv : tiny M^1017 ≤ 1/M*tiny M^249 := by
    rw [one_div,←tiny_512 hp,←pow_add]
    exact pow_le_pow_of_le_one ht.le (tiny_small (hN.trans hm)) (by decide)
  have he : 2*K*tiny M^249 ≤ F := by
    rw [tiny_pow hp,hF]
    refine (mul_le_mul h₂ (Real.rpow_le_rpow_of_nonpos hn hm
      (by norm_num : (-1/512:ℝ)*↑(249:ℕ) ≤ 0)) (by positivity) (by positivity)).trans_eq ?_
    rw [←Real.rpow_add hn]
    congr 1
    norm_num
  have h₃ : A*(D/M*Real.exp (-(t-u))) ≤ F * Real.exp (r-t) := by
    rw [←mul_assoc,←mul_div_assoc]
    exact mul_le_mul hc (Real.exp_le_exp.mpr (by linarith only [hu])) (Real.exp_pos _).le hf
  have h₄ : A*(D*tiny M^1017 + D/M*tiny M^249) ≤ F*(1/N) := by
    refine le_trans (b:=A*(D*(1/M*tiny M^249) + D/M*tiny M^249)) (by gcongr) ?_
    rw [show A*(D*(1/M*tiny M^249) + D/M*tiny M^249) = 2*K*tiny M^249*(1/M)
      by unfold K; ring]
    exact mul_le_mul he (one_div_le_one_div_of_le hn hm) (by positivity) hf
  rw [add_assoc,mul_add,plainCost,add_comm (1/N),mul_add (1/Tangent.Origin.root N^48)]
  exact add_le_add h₃ h₄

theorem PeelControl.full_angle (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ {a : Course (Space Ω) m}, N ≤ a.i.length → a.i.length = a.N →
      ObservedRecord W φ q m L B J rates a (a.r.k-1) →
      ∀ j < a.r.k, ∀ t ∈ a.r.arc j,
      ∀ u, a.r.logPoint 0 ≤ u → ∀ i l k,
        Tangent.Cubic.damping (radiusTime t) k *
          ‖rawAngle (supply P) (courseField a j t) (direction i l) k‖ ≤
        plainCost N u t * Tangent.Cubic.weight (radiusTime t) k := by
  obtain ⟨_,D,_,hD,hg⟩ := WickPrefix.cumulants (scope:=fun _ => True) h hb d
  obtain ⟨U,hU⟩ := eventually_atTop.mp hg
  have ha₀ : 0 ≤ 2*TwoLoop.Physical.Character.allowance :=
    by linarith only [TwoLoop.Physical.Character.allowance_lo]
  filter_upwards [whole_price ha₀ hD,eventually_ge_atTop U]
    with N hp hU' a ha _ ho j hj t ht u hu i l k
  have hi : a.r.k - 1 < a.r.k := by omega
  let v : Visit (law P : Measure (Space Ω)) (fun _ : Course (Space Ω) m => True) :=
    ⟨a,trivial,a.r.k-1,hi,(a.r.tiles _).label 0,fun j hj => (ho.2.1 j hj).safe⟩
  have hj' : j ≤ v.j := by change j ≤ a.r.k-1; omega
  have hh := (hU _ (hU'.trans ha) v rfl ho j hj' t ht).2.2
  let r := full v
  have hx := full_arc (b:=v) hj' ht
  have hm : radiusTime t ≤ 1 := (r.interval (j:=j) hx).2.trans (a.r.unit _ hj)
  have he := r.mean_regular ho.1.origin d.moving hj' hx
  have ht₀ := raw_angle he.input he.field hm k i l
  have hw : courseField a j t = r.field j t := track_field r ho.1.origin hj' hx
  rw [MeanPath.weight] at hh
  rw [←hw] at ht₀
  refine ht₀.trans (mul_le_mul_of_nonneg_right ?_ (Tangent.Cubic.weight_pos (Mass.pos _) _).le)
  exact (mul_le_mul_of_nonneg_left hh ha₀).trans (hp ha hu t)

end Critical.Shield.Method

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSuffixAngleLawInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Cubic.Feed (plainCost)
variable {rates : Contact.Rates} {tail : TailRange}

def WholeAngle (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) :=
  ∀ {M θ : ℝ} {g : Gauge W φ m B M} {x : State} {u : ℝ},
    Fit N M θ → MeanPath.Interior (g.sample x) P R u → Trajectory.Body.Safe β J M x →
    ∀ (h : g.Room (-M,x,0)) (s₀ : ℝ) (X : Bloc) {j : ℕ}, j < g.grid.k →
    ∀ {t : ℝ}, t ∈ g.grid.arc j → 

      ∀ r, g.grid.logPoint 0 ≤ r → ∀ i l k,
        Cubic.damping (radiusTime t) k *
          ‖Cubic.Feed.reflectedPlain law₀ (h.records s₀ X j t) (TwoLoop.Return.Difference.direction i l) k‖ ≤
        plainCost N r t * Cubic.weight (radiusTime t) k

theorem whole_angle (hc : PeelControl W φ q m 2 B J rates tail) (d : Family m)
    (hb : 0 < B) (hr : 5*R ≤ rates.height φ β J) :
    ∀ᶠ N in atTop, WholeAngle W φ m B J R N := by
  filter_upwards [hc.full_angle hb d] with N he M θ g x u p hi hx h s₀ X j hlt t ht r hₘ i l k
  rw [h.ordinary_angle s₀ X hlt.le ht]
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

  have h₃ : (g.sample x).r.logPoint 0 ≤ r := by
    change (g.mesh x).logPoint 0 ≤ r
    unfold Mesh.logPoint
    rwa [← h₀,← h₁]
  refine he (a:=g.sample x) ?_ ?_ ho j hj' t ht' r h₃ i l k
  · rw [g.at_length]
    exact p.low
  · rw [g.at_length]
    rfl

open Alarm.OffBall Alarm.OffBall.Collar Alarm.OffBall.Source Alarm.OffBall.Source.Scan
open Outer.Modulation Outer Outer.Residual Tangent.Even

theorem trajectory_angles
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (hb : 0 < B) (b : Family m) (hT : TalentiSharpSobolev4) (R : ℝ) :
    ∀ᶠ J in atTop, ∀ᶠ N in atTop, WholeAngle W φ m B J R N := by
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
  exact whole_angle ht b hb hr

end Room
end Gauge
end Critical.Shield.Method.Vary
