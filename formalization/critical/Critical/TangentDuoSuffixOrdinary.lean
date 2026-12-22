import Critical.TransitArcSourceActual
import Critical.MeanTrack
import Critical.TransitArcGainForce

/-! No retained-window cutoff in the ordinary low modes. The full scan has
the same physical field at every arc, and the zero and even frequencies
are controlled by the original localization and the first cumulant. -/
noncomputable section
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

theorem scan_even (h : b.p.Origin W φ L B) (hj : j ≤ b.j) (ht : t ∈ b.p.r.arc j)
    (k : Grid 4) :
    (∫ z, obs (-k) (courseField b.p j t z) ∂supply P) =
      (∫ z, obs k (courseField b.p j t z) ∂supply P) := by
  let a := full b
  have hx := full_arc (b:=b) hj ht
  rw [track_field a h hj hx]
  apply integral_congr_ae
  filter_upwards with z
  change (⟪torusOperatorMode 1 (-k),a.field j t z (torusOperatorMode 1 (-k))⟫_ℂ).re =
    (⟪torusOperatorMode 1 k,a.field j t z (torusOperatorMode 1 k)⟫_ℂ).re
  rw [← unitTorusL2Conjugation_mode, ← field_real a h hj hx,inner_unitTorusL2Conjugation,
    Complex.conj_re]

theorem PeelControl.scan_low (h : PeelControl W φ q m L B J rates e) (d : Family m) :
    ∀ᶠ c in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      c^16 ≤ b.p.i.length → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ j ≤ b.j, ∀ t ∈ b.p.r.arc j, ∀ k, Low k →
        |(∫ z, obs k (courseField b.p j t z) ∂supply P) -
          (∫ z, obs 0 (courseField b.p j t z) ∂supply P)| ≤ 1/c^12 := by
  obtain ⟨H,γ,N₀,hH,hγ,hs⟩ := OffBall.Source.Scan.tape_sources (L := L+1) (B := B) W φ m d.profiles
    (by norm_num : (0:ℝ)<1/16) (1/16)
  let A := max (32*Real.pi) (2*m.separation φ (L+1) B)
  have hC := tally_nonneg hH A γ 1
  have hκ := pace_pos hγ
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp (h 1 one_pos)
  letI : Fintype {k : Grid 4 // Low k} := Tangent.Cubic.Feed.finite_low.fintype
  have hw₀ := eventually_all.mpr (fun k : {k : Grid 4 // Low k} => mode_estimate k.1 hC hκ)
  filter_upwards [eventually_ge_atTop Q,hw₀,eventually_ge_atTop (1:ℝ),eventually_ge_atTop N₀]
    with c hc hw hc' hN
  intro b hl ha j hj t ht k hk
  have hl' := (le_self_pow₀ hc' (by decide : (16:ℕ) ≠ 0)).trans hl
  have hn := hQ b.p.i.length (hc.trans hl')
  have ho := ha.1.origin
  let r := full b
  have hx := full_arc (b:=b) hj ht
  obtain ⟨h₁,h₂⟩ := r.interval (j:=j) hx
  have hu := h₂.trans (b.p.r.unit _ (hj.trans_lt b.inside))
  have hp := (pad_tape ho (hj.trans_lt b.inside) h₁).trans
    (mul_le_mul_of_nonneg_right (le_max_right (32*Real.pi) _) (Real.exp_pos _).le)
  have h₀ : 1/16*(Real.exp t)^2 = radiusTime t/16 := by unfold radiusTime; ring
  have h₃ : 4*(radiusTime t/16) ≤ 1 := by
    unfold radiusTime
    linarith only [hu]
  have h₄ := spread_tape (hs ho (hN.trans hl') r j hj t hx (peeling t) h₀.le h₀.ge h₃)
    (field_real r ho hj hx) (hj.trans_lt b.inside) (le_max_left _ _) hp hH hγ (by decide : 1 ≤ 4)
  have h₂ := ha.2.2
  have hm := (hn b.p rfl ha.1 j (hj.trans b.inside.le) t ht
    ⟨fun i hi => h₂ i (by omega),fun y hy _ => h₂ j (by omega) y hy,
      (h₂ j (by omega) t ht).le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩
    (fun i hi => ha.2.1 i (hi.trans_le hj))).1.first
  have hfield := track_field r ho hj hx
  rw [hfield] at hm
  obtain ⟨U,hU⟩ := (r.mean_inputs ho hj hx).field.bound
  have ht' : Limited (fun _ : Fin 1 => r.field j t) :=
    ⟨fun _ => (r.mean_inputs ho hj hx).measurable,|U|,abs_nonneg _,
      fun _ z => (hU z).trans (le_abs_self U)⟩
  have hg : 0 ≤ coupling b.p.i.strength b.p.i.ε :=
    (div_pos b.p.i.coupling_pos (Real.sqrt_pos.mpr b.p.i.length_pos)).le
  have ha' := (projected_bound (μ := μ₀) k (r.mean_inputs ho hj hx)).trans
    (hw ⟨k,hk⟩ hu hg (low_magnitude ha hc' hl) (ht'.cont μ₀ (peeling t)) h₄ hm)
  rw [abs_sub_comm]
  refine le_trans (le_of_eq ?_) ha'
  rw [← hfield]
  change _ = |(∫ z, obs 0 (courseField b.p j t z) ∂supply P) -
    ((∫ z, obs k (courseField b.p j t z) ∂supply P) +
      (∫ z, obs (-k) (courseField b.p j t z) ∂supply P))/2|
  rw [scan_even ho hj ht,add_self_div_two]

theorem PeelControl.whole_course (h : PeelControl W φ q m L B J rates e) (d : Family m) :
    ∀ᶠ N in atTop, ∀ {a : Course (Space Ω) m}, N ≤ a.i.length → a.i.length = a.N →
      ObservedRecord W φ q m L B J rates a (a.r.k-1) →
      ∀ j < a.r.k, ∀ t ∈ a.r.arc j,
      ∀ k, Low k → |(∫ z, obs k (courseField a j t z) ∂supply P) -
        (∫ z, obs 0 (courseField a j t z) ∂supply P)| ≤ meanSize (Tangent.Origin.root N) := by
  have he := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)
  filter_upwards [he.eventually (h.scan_low (scope:=fun _ => True) d),eventually_gt_atTop (0:ℝ)]
    with N hm hp a ha _ ho j hj t ht k hk
  have hi : a.r.k - 1 < a.r.k := by omega
  let v : Visit (law P : Measure (Space Ω)) (fun _ : Course (Space Ω) m => True) :=
    ⟨a,trivial,a.r.k-1,hi,(a.r.tiles _).label 0,fun j hj => (ho.2.1 j hj).safe⟩
  have hc : (N^(1/16:ℝ))^16 ≤ a.i.length := by
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
    exact ha
  have hh := hm v hc ho j (show j ≤ a.r.k-1 by omega) t ht k hk
  rw [recover_size hp] at hh
  exact hh

end Critical.Shield.Method

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSuffixOrdinaryInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def WholeModes (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) :=
  ∀ {M θ : ℝ} {g : Gauge W φ m B M} {x : State} {u : ℝ},
    Fit N M θ → MeanPath.Interior (g.sample x) P R u → Trajectory.Body.Safe β J M x →
    ∀ (h : g.Room (-M,x,0)) (s₀ : ℝ) (X : Bloc) {j : ℕ}, j < g.grid.k →
    ∀ {t : ℝ}, t ∈ g.grid.arc j →
      (∀ k, Low k → ‖Cubic.Feed.Z law₀ (h.records s₀ X j t) k -
        Cubic.Feed.Z law₀ (h.records s₀ X j t) 0‖ ≤ meanSize (Tangent.Origin.root N)) ∧
      Cubic.Feed.Reflected law₀ (Readout.reference h.data) t (h.records s₀ X j t)

theorem whole_modes (hc : PeelControl W φ q m 2 B J rates tail) (d : Family m)
    (hr : 5*R ≤ rates.height φ β J) :
    ∀ᶠ N in atTop, WholeModes W φ m B J R N := by
  filter_upwards [hc.whole_course d] with N he M θ g x u p hi hx h s₀ X j hlt t ht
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
  refine ⟨?_,?_⟩
  · intro k hk
    rw [h.ordinary_contrast s₀ X hlt.le ht k]
    exact he (a:=g.sample x) (by rw [g.at_length]; exact p.low)
      (by rw [g.at_length]; rfl) ho j hj' t ht' k hk
  intro k
  have hv : (g.sample x).r.k-1 < (g.sample x).r.k := by omega
  let v : Visit (law P : Measure (Space Ω)) (fun _ : Course (Space Ω) m => True) :=
    ⟨g.sample x,trivial,_,hv,((g.sample x).r.tiles _).label 0,
      fun i hi' => (ho.2.1 i hi').safe⟩
  have hk : g.observedMean x j t (-k) = g.observedMean x j t k :=
    scan_even (b:=v) ho.1.origin (show j ≤ (g.sample x).r.k-1 by omega) ht' k
  have hω : (Readout.reference h.data).ω (-k) = (Readout.reference h.data).ω k :=
    TwoLoop.Physical.symbol_even (G:=h.data.G) k
  simp only [Cubic.Feed.P,h.ordinary_observed s₀ X hlt.le ht,hk,
    Cubic.coeff,multiplier,hω,Complex.mul_im,Complex.ofReal_im,zero_mul,mul_zero,add_zero,and_self]

end Room
end Gauge
end Critical.Shield.Method.Vary
