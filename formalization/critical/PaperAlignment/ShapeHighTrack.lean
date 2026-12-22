import PaperAlignment.ShapeHighDelayed

/-! A common visit type for a sequence with varying profile. The
origin proof at time n is recovered with the actual profile χ n. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighTrackN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


open Alarm.OffBall.Source.Scan

namespace Voyage
variable (a : Voyage v W χ L B J rates e K)

def visit (n : ℕ) : Visit (law P : Measure (Space Ω))
    (fun p : Course (Space Ω) m => ∃ ϕ, p.Origin W ϕ (L+1) B) where
  p := (v n).a
  allowed := ⟨χ n,(a.valid n).record.origin⟩
  j := (v n).prev 0
  inside := a.earlier_mesh n 0
  u := ((v n).a.r.tiles ((v n).prev 0)).label (v n).u
  past _ hi := ((a.valid n).safe _ (hi.trans (a.earlier n 0))).safe

theorem origin (n : ℕ) : (a.visit n).p.Origin W (χ n) (L+1) B :=
  (a.valid n).record.origin

theorem delayed_before (n j : ℕ) : (v n).prev j ≤ (a.visit n).j :=
  Nat.sub_le_sub_left (by omega : 0+2 ≤ j+2) _

theorem rlog (n i : ℕ) (hi : i ≤ (a.visit n).j+1) :
    (full (a.visit n)).logRadius i = (v n).a.r.logPoint i := by
  rw [Mesh.logPoint,min_eq_left (show i ≤ (v n).a.r.k from hi.trans (a.visit n).inside)]
  rfl

include a in
theorem radius (n j : ℕ) :
    Real.exp ((v n).date j) ≤ Real.exp (v n).x := by
  have hh : (v n).prev j+1 ≤ (v n).j := a.earlier n j
  exact Real.exp_le_exp.mpr (((v n).a.r.logPoint_mono hh).trans (a.valid n).arc.1)

include a in
theorem ratio_eq (n j : ℕ) :
    Real.exp ((v n).date j)/Real.exp (v n).x = (v n).relative j := by
  have he := (v n).date_time j (a.earlier_mesh n j)
  rw [relative,← he,Real.sqrt_div (Mass.pos _).le,radiusTime,radiusTime,
    Real.sqrt_sq (Real.exp_pos _).le,Real.sqrt_sq (Real.exp_pos _).le]

theorem interval_of_arc (n i : ℕ) (hi : i ≤ (a.visit n).j) {x : ℝ}
    (hx : x ∈ (v n).a.r.arc i) :
    x ∈ Icc ((full (a.visit n)).logRadius i) ((full (a.visit n)).logRadius (i+1)) := by
  rw [a.rlog _ _ (Nat.le_succ_of_le hi),a.rlog _ _ (Nat.succ_le_succ hi)]
  exact hx

theorem below (n : ℕ) : (v n).fine ≤ (v n).firstDate := by
  rw [firstDate]
  split
  · exact le_rfl
  · rename_i h; exact (lt_of_not_ge h).le

theorem layout (j : ℕ) :
    ∀ᶠ n in atTop, Scan.Segment (full (a.visit n)) (v n).index ((v n).prev j)
      (v n).firstDate ((v n).date j) (Real.exp (v n).x) 20 := by
  filter_upwards [a.earlier_index j,a.large.eventually_ge_atTop 2] with n hn hN
  let b := v n
  let r := full (a.visit n)
  have hj : b.prev j ≤ r.k := a.delayed_before n j
  have hi := hn.trans hj
  have hc : b.firstDate ∈ Icc (r.logRadius b.index) (r.logRadius (b.index+1)) := by
    have h := (a.valid n).segment_mem hN b.index
    rw [segment,if_pos rfl] at h
    exact a.interval_of_arc _ _ hi h
  have h₀ : b.date j ∈ Icc (r.logRadius (b.prev j)) (r.logRadius (b.prev j + 1)) :=
    a.interval_of_arc n _ hj (b.a.r.arc_right _)
  have hu : b.firstDate ≤ b.date j :=
    hc.2.trans ((a.rlog n _ (Nat.succ_le_succ hi)).le.trans
      (b.a.r.logPoint_mono (Nat.succ_le_succ hn)))
  refine ⟨hn,hj,hc,h₀,hu,a.radius n j,?_⟩
  have hh : b.date j ≤ b.x := Real.exp_le_exp.mp (a.radius n j)
  have hl : r.logRadius b.index ≤ b.x := hc.1.trans (hu.trans hh)
  have hf := below (v := v) n
  change Real.log (b.N^(-20:ℝ)*Real.exp b.x) ≤ b.firstDate at hf
  have h₁ : 0 < b.N := b.a.i.length_pos
  rw [Real.log_mul (Real.rpow_pos_of_pos h₁ _).ne' (Real.exp_pos _).ne',
    Real.log_rpow h₁,Real.log_exp] at hf
  change 1 + |Real.log (Real.exp (r.logRadius b.index)/Real.exp b.x)| ≤ 20*(1+Real.log b.N)
  rw [Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp,
    abs_of_nonpos (sub_nonpos.mpr hl)]
  linarith only [hf,hc.2,duration r (j := b.index) hi]

theorem point_estimates {u : TailRange} {H : ℝ} (hK : H ≤ K)
    (hp : ∀ᶠ N in atTop, ∀ {φ : UnitTorusMollifier} {m : Method q.setup} {p : Course (Space Ω) m}, p.i.length = N →
      AdmissibleRecord W φ q m L B J p →
      ∀ {i}, i ≤ p.r.k → ∀ {x}, x ∈ p.r.arc i →
      PeelPoints p P i x e.f e.z H e.c → ∀ K', NearPoints p P i x u.f u.z K' u.c) :
    Scan.PointEstimates a.visit u.f u.z u.c := by
  intro D _
  filter_upwards [a.large.eventually hp] with n hn
  intro i hi x hfield
  have h₀ : i < (a.visit n).p.r.k := hi.trans_lt (a.visit n).inside
  have hx : x ∈ (a.visit n).p.r.arc i := by
    rw [Mesh.arc,Mesh.logPoint,Mesh.logPoint,min_eq_left h₀.le,min_eq_left h₀]
    exact hfield
  have ht := hi.trans_lt (a.earlier n 0)
  have hs := (a.valid n).past.peel _ ht _ hx
  have hh : NearPoints (a.visit n).p P i x u.f u.z D u.c :=
    hn rfl (a.valid n).record (ht.le.trans (a.valid n).level) hx (PointCut.shrink hs hK) D
  rw [NearPoints,track_field _ (a.origin n) hi hfield] at hh
  exact hh

end Voyage
end PointCut.Look
end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighCoupledN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


open Alarm.OffBall.Source.Scan
set_option maxRecDepth 3400


namespace Voyage
variable (a : Voyage v W χ L B J rates e K)
    {T : ℝ}

theorem centered_law (hmv : MovingProbes m) (n j : ℕ)
    (hseg : Scan.Segment (full (a.visit n)) (v n).index ((v n).prev j)
      (v n).firstDate ((v n).date j) (Real.exp (v n).x) 20)
    (e g : Endpoint) (he : tsupport e.f ⊆ rareCenteredOpenCell (1/Real.exp (v n).x))
    (hg : tsupport g.f ⊆ rareCenteredOpenCell (1/Real.exp (v n).x))
    (d : Scan.Probe (Real.exp (v n).x) T)
    (hd : ∀ V, d.eval V = (Scan.weight e g)⁻¹ *
      Flux.pair ((v n).profile j e he) ((v n).profile j g hg) V) (t : ℝ) :
    let b := v n
    let r := full (a.visit n)
    (supply P).real {z | t < |(Scan.weight e g)⁻¹ * b.comparison P j e.test g.test z|} =
      (supply P).real {z | t < |Scan.reading r d (b.prev j) (b.date j) z -
        Scan.reading r d b.index b.firstDate z|} := by
  intro b r
  let c := (Scan.weight e g)⁻¹
  let F := b.profile j e he
  let G := b.profile j g hg
  let T := torusTranslationIsometry b.u
  have hc : ∀ (V : Space Ω → UnitTorusOperator) z,
      c * centeredKernelStatistic (supply P) (fun u =>
        radiusTime b.x*Flux.pair (b.smooth j e.test) (b.smooth j g.test) (V u)) z =
        Scan.amount (supply P) c (T F) (T G) V z := by
    intro V z
    simp only [Scan.amount,centeredKernelStatistic,b.pair_eq j e g he hg,mul_sub,integral_const_mul]
    rfl
  have hh : ∀ V z, centeredKernelStatistic (supply P) (fun u => d.eval (V u)) z =
      Scan.amount (supply P) c F G V z := by
    intro V z
    simp only [centeredKernelStatistic,Scan.amount,hd]
    rfl
  have hr := (a.origin n)
  have heq := coupled_law r hr hmv hseg.indices hseg.last hseg.start hseg.stop c F G b.u t
  dsimp only at heq
  have hu : courseField b.a (b.prev j) (b.date j) =
      r.field (b.prev j) (b.date j) := track_field r hr hseg.last hseg.stop
  have hl : courseField b.a b.index b.firstDate = r.field b.index b.firstDate :=
    track_field r hr (hseg.indices.trans hseg.last) hseg.start
  change (supply P).real {z | t < |c * b.comparison P j e.test g.test z|} = _
  simp only [comparison,reading,Scan.reading,mul_sub,hc,hh,hu,hl]
  exact heq

end Voyage
end PointCut.Look
end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighInitialLawN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 228000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


open Alarm.OffBall.Source.Scan
set_option maxRecDepth 3400


namespace Voyage
variable (a : Voyage v W χ L B J rates e K)
    {T : ℝ}

def first (n j : ℕ) (f g : EuclideanRealL2) :=
  let b := v n
  centeredKernelStatistic (supply P) (fun z =>
    radiusTime b.x*Flux.pair (b.smooth j f) (b.smooth j g) (Boot.first (a.visit n) z))

theorem first_eq (n j : ℕ) (hN : 2 ≤ (v n).N) (ht : ¬ (v n).Late)
    (f g : EuclideanRealL2) (z : Space Ω)
    (hz : z ∉ changed (χ n) (Seed.copy W 0) B (v n).a.i) :
    (v n).initialPart W (χ n) j f g z = a.first n j f g z := by
  let b := v n
  let V := a.visit n
  let F := b.smooth j f
  let G := b.smooth j g
  let t := radiusTime b.x
  have hp : 0 < V.time := V.p.r.pos _
  have hx : V.time • Flux.pair (((t/V.time:ℝ):ℂ) • F) G = t • Flux.pair F G := by
    ext A
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,Flux.pair_apply,inner_smul_left,
      Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    field_simp
  obtain ⟨_,hc⟩ := (a.origin n).born
  have hh := Boot.centered_pair (v := V) hc (((t/V.time:ℝ):ℂ) • F) G z hz
  dsimp only at hh
  rw [hx] at hh
  have hs : Boot.start V = b.a.r.logPoint 0 := a.rlog n _ (Nat.zero_le _)
  have he : courseField b.a 0 (b.a.r.logPoint 0) = (full V).field 0 (Boot.start V) := by
    rw [← hs]
    exact track_field (full V) (a.origin n) (Nat.zero_le _) (Boot.start_region V)
  rw [initialPart,(a.valid n).early_index hN ht,firstDate,if_neg ht,fromCut,if_neg ht,reading,he]
  exact hh.symm

theorem first_law {c : ℝ} (hmv : MovingProbes m) (n j : ℕ)
    (h : (a.visit n).p.Born W (χ n) (L+1) B c)
    (e g : Endpoint) (he : tsupport e.f ⊆ rareCenteredOpenCell (1/Real.exp (v n).x))
    (hg : tsupport g.f ⊆ rareCenteredOpenCell (1/Real.exp (v n).x))
    (d : Scan.Probe (Real.exp (v n).x) T)
    (hd : ∀ V, d.eval V = (Scan.weight e g)⁻¹ *
      Flux.pair ((v n).profile j e he) ((v n).profile j g hg) V) (t : ℝ) :
    (supply P).real {z | t < |(Scan.weight e g)⁻¹ * a.first n j e.test g.test z|} =
      (supply P).real {z | t < |Boot.testAt (a.visit n) d z|} := by
  let b := v n
  let c := (Scan.weight e g)⁻¹
  let F := b.profile j e he
  let G := b.profile j g hg
  let T := torusTranslationIsometry b.u
  let U := Boot.first (a.visit n)
  have hc : ∀ z, c * a.first n j e.test g.test z =
        Scan.amount (supply P) c (T F) (T G) U z := by
    intro z
    simp only [first,Scan.amount,centeredKernelStatistic,(v n).pair_eq j e g he hg (Boot.first (a.visit n)),mul_sub,integral_const_mul]
    rfl
  have hh : Boot.testAt (a.visit n) d = Scan.amount (supply P) c F G U := by
    simp only [Boot.testAt,Scan.amount,hd]
    rfl
  change (supply P).real {z | t < |c * a.first n j e.test g.test z|} = _
  simp only [hc,hh]
  exact Boot.shift h hmv c F G b.u t

end Voyage
end PointCut.Look
end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighInitialRatioN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


open Alarm.OffBall.Source.Scan
set_option maxRecDepth 3400

namespace Voyage
variable (a : Voyage v W χ L B J rates e K)

def initialRatio (n : ℕ) := Real.exp (Boot.start (a.visit n))/Real.exp (v n).x

theorem initial_pos (n : ℕ) : 0 < a.initialRatio n :=
  div_pos (Real.exp_pos _) (Real.exp_pos _)

theorem initial_before (n j : ℕ) : Boot.start (a.visit n) ≤ (v n).date j := by
  rw [Boot.start,a.rlog _ _ (Nat.zero_le _)]
  exact (v n).a.r.logPoint_mono (Nat.zero_le _)

theorem initial_le (n : ℕ) : Real.exp (Boot.start (a.visit n)) ≤ Real.exp (v n).x :=
  (Real.exp_le_exp.mpr (a.initial_before n 0)).trans (a.radius n 0)

theorem initial_limit : Tendsto a.initialRatio atTop (𝓝[>] 0) := by
  rw [nhdsWithin,tendsto_inf,tendsto_principal]
  refine ⟨?_,Eventually.of_forall fun n => a.initial_pos n⟩
  have he := a.depth_zero.sqrt
  rw [Real.sqrt_zero] at he
  refine tendsto_order.mpr ⟨fun r hr => Eventually.of_forall fun n => hr.trans (a.initial_pos n),?_⟩
  intro r hr
  obtain ⟨j,hj⟩ := (he.eventually (gt_mem_nhds hr)).exists
  filter_upwards [((a.ratio j).sqrt.eventually (gt_mem_nhds hj))] with n hn
  have hh : a.initialRatio n ≤ (v n).relative j := by
    rw [← a.ratio_eq]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (a.initial_before n j)) (Real.exp_pos _).le
  exact hh.trans_lt hn

theorem initial_depth (n : ℕ) (h : ¬ (v n).Late) :
    1+|Real.log (a.initialRatio n)| ≤ 20*(1+Real.log (v n).N) := by
  have hh : Boot.start (a.visit n) ≤ (v n).x := Real.exp_le_exp.mp (a.initial_le n)
  have he : (v n).fine < Boot.start (a.visit n) := by
    rw [Boot.start,a.rlog _ _ (Nat.zero_le _)]
    exact lt_of_not_ge h
  change Real.log ((v n).N^(-20:ℝ)*Real.exp (v n).x) < _ at he
  have h₁ : 0 < (v n).N := (v n).a.i.length_pos
  rw [Real.log_mul (Real.rpow_pos_of_pos h₁ _).ne' (Real.exp_pos _).ne',
    Real.log_rpow h₁,Real.log_exp] at he
  rw [initialRatio,Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne',Real.log_exp,
    Real.log_exp,abs_of_nonpos (sub_nonpos.mpr hh)]
  linarith only [he]

end Voyage
end PointCut.Look
end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighInitialTailN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


open Alarm.OffBall Alarm.OffBall.Source.Scan
set_option maxRecDepth 3400

namespace Voyage
variable (a : Voyage v W χ L B J rates e K)
    {A M : ℝ} {X : ℕ → Space Ω → ℝ}

theorem first_paid (hc : 1 ≤ A)
    (hz : ∀ n, (v n).Late → ∀ z, X n z = 0)
    (he : ∀ᶠ n in atTop, ¬ (v n).Late → ∃ Y : Space Ω → ℝ,
      Nonempty (Colored (supply P) (v n).N (a.initialRatio n) A 8 Y) ∧
      ∀ t : ℝ, (supply P).real {z | t < |X n z|} = (supply P).real {z | t < |Y z|}) :
    Alarm.Paid a.visit M X (fun _ => 0) := by
  let J := |Alarm.rate M|+2
  have hj : 0 < J := by unfold J; positivity
  let C := A+20
  have ha := zero_lt_one.trans_le hc
  have hc' : 0 < C := by unfold C; positivity
  let D := Colored.coeff C J
  have hd : 0 < D := Colored.coeff_pos hc' hj
  have hs := (envelope_limit a.large a.initial_limit 7).const_mul (D*(20^4+2))
  rw [mul_zero] at hs
  refine ⟨_,hs,|Alarm.rate M|+1,by linarith only [le_abs_self (Alarm.rate M)],?_⟩
  have hr : |Alarm.rate M|+1 < J := by unfold J; linarith
  filter_upwards [he,a.large.eventually_ge_atTop 1,
    a.large.eventually (eventually_poly_mul_exp_neg_le_exp (C:=4) (p:=0) hr),
    a.large.eventually (Colored.bound (μ:=supply P) hc' hj 8)] with n hn hl ht hpay
  have hu := a.initial_pos n
  by_cases hh : (v n).Late
  · have hs : 0 ≤ D*(20^4+2)*OffBall.envelope (v n).N (a.initialRatio n) 7 := by
      have hh := Real.log_nonneg hl
      have hp := zero_lt_one.trans_le hl
      unfold OffBall.envelope
      positivity
    simp only [zero_add,hz n hh,norm_zero,not_lt.mpr hs,Set.setOf_false,measure_empty,zero_le]
  obtain ⟨Y,⟨b⟩,hy⟩ := hn hh
  have hu' : a.initialRatio n ≤ 1 := (div_le_one (Real.exp_pos _)).mpr (a.initial_le n)
  have hv := a.initial_depth n hh
  have hC : A ≤ C := le_add_of_nonneg_right (by norm_num)
  have hh : 1+|Real.log (a.initialRatio n)| ≤ C*(1+Real.log (v n).N) :=
    hv.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha.le)
      (add_nonneg zero_le_one (Real.log_nonneg hl)))
  have hb := hpay hu hh (b.inflate ha.le hC hl hu)
  rw [Real.rpow_zero,mul_one,← neg_mul (|Alarm.rate M|+1)] at ht
  rw [← ofReal_measureReal (μ := (law P : Measure (Space Ω))) (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  simp only [zero_add,Real.norm_eq_abs]
  change (supply P).real {z | _ < |X n z|} ≤ _
  rw [hy]
  exact (measureReal_mono (fun _ hu'' => lt_of_le_of_lt (Boot.initial_bound hd.le hl hu hu' hv)
    hu'')).trans (hb.trans ht)

end Voyage
end PointCut.Look
end Critical.Shield.Method
end
