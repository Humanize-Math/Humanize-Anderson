import Critical.TransitBorderActive
import Critical.TransitSeedLaws

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitBorderWrapInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}


open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}

open Critical.Shield.Reset
namespace Border


def Cells (g : Gauge W φ m B A) (v : Gauge W φ m B M) (x : Trajectory.Body)
    (u : Mesh q.setup M g.startTime) :=
  let p := record v.pos x
  let d := Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic
  let f := g.edgePaint v x u
  ∀ j < u.k, Seed.Local (law P : Measure (Space Ω))
    ((f.flow u g.rolling_good.2.1.1).layer d j) ((f.masks u).cell j)
    ((u.tiles j).region (q.R*M)) (q.A M (u.t (j+1))) q.δ
    ((u.t (j+1))^2*Real.exp (-5*M))

theorem edge (g : Gauge W φ m B A) (v : Gauge W φ m B M)
    (u : Mesh q.setup M g.startTime)
    (hb : β ≤ 1/100000000) (hr : 40 ≤ R) (hM : M = (⌊A⌋₊:ℝ)+1)
    (hw : ∀ l ≥ A, ∃ v : Gauge W φ m B l, v.Works J R)
    (hin : IncomingFacts W φ m B J R N) (hn : N ≤ A)
    (hx : Trajectory.Body.Safe β J M x)
    (hv : Through (v.sample x) P (-(2*β)*M) R)
    (hc : Cells g v x u) : g.EdgeSites v x u := by
  have hh := active g v x u (by linarith only [hb]) hr hM hw hin hn hx hv
  have ht := Seed.View.cutoff u (g.border v x ((Nat.lt_floor_add_one A).le.trans_eq hM.symm)
    hM.le) hb
  unfold Gauge.EdgeSites
  intro p d f j hj
  refine ⟨?_,hc j (hj.trans_le ht.1)⟩
  intro z
  have h₀ : f.m j = (sheet W (g.edgeCourse v x u) ⌊A⌋₊ j).m :=
    (m.rule W u (Readout.reference p) ⌊A⌋₊).equation u g.rolling_good.2.1.1 d j
  refine (measureReal_mono ?_).trans (hh j hj z)
  intro ω hω
  obtain ⟨y,hy,hy'⟩ := (f.active_iff u j z ω).mp hω
  rw [h₀] at hy'
  exact ⟨y,hy,hy'⟩

theorem integer (hb : β ≤ 1/100000000) (hr : 40 ≤ R)
    (hw : ∀ᶠ l in atTop, ∃ v : Gauge W φ m B l, v.Works J R)
    (hin : ∀ᶠ N in atTop, IncomingFacts W φ m B J R N)
    (hc : ∀ᶠ A in atTop, ∀ {M : ℝ} (g : Gauge W φ m B A) (v : Gauge W φ m B M)
      (x : Trajectory.Body) (u : Mesh q.setup M g.startTime),
      M = (⌊A⌋₊:ℝ)+1 → Trajectory.Body.Safe β J M x → Cells g v x u) :
    ∀ᶠ N in atTop, IntegerSites W φ m B J R N := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hw.and hc)
  filter_upwards [hin,eventually_ge_atTop T] with N hN h₁ L _ hu n _ hn g w h he v
  obtain ⟨v',i,hi⟩ := h.gauge
  have hM : -w.1 = (⌊max N (n:ℝ)⌋₊:ℝ)+1 := by
    have hh : ⌊max N (n:ℝ)⌋₊ = n :=
      (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans (le_max_right _ _))).mpr
      ⟨le_max_right _ _,max_lt hn (by linarith)⟩
    rwa [hh]
  have h₀ := h₁.trans (le_max_left N (n:ℝ))
  have hl := (Nat.lt_floor_add_one (max N (n:ℝ))).le.trans_eq hM.symm
  obtain ⟨u⟩ := g.border_grid (by linarith only [hb]) hl hM.le
  refine ⟨u,edge g v u hb hr hM (fun l h => (hT _ (h₀.trans h)).1) hN (le_max_left _ _)
    hi.valid ?_ ((hT _ h₀).2 g v w.2.1 u hM hi.valid)⟩
  have ht : -(2*β)*(-w.1) < -β*(-w.1) := by nlinarith only [q.beta,v.pos]
  refine (v.through v _ le_rfl rfl ht).mp ((v.through v' _ le_rfl rfl ht).mpr ?_)
  intro k hk t hu' ht'
  exact hi.cap k hk t hu' (ht'.trans (by nlinarith only [h.bottom,hu,q.beta]))

end Border
end Critical.Shield.Method.Vary
