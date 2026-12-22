import Critical.TransitArcDisplacement
import Critical.AlarmBridgeField

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcMassStepInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




namespace Gauge
variable {g : Gauge W φ m B N} {norms : Collar.normalized m}

theorem mass_between (hx : Trajectory.Body.Safe β J N x)
    (hz : Trajectory.Body.Safe β J N z) (he : x.2 = z.2)
    (hc : c ∈ Icc x.1 z.1) : Trajectory.Body.Safe β J N (c,x.2) := by
  have hb : |c-1| < J*x.2.1^2/(Real.exp (-N))^2 := by
    have hu := hz.bound
    rw [← he] at hu
    exact abs_lt.mpr ⟨by linarith only [hc.1,(abs_lt.mp hx.bound).1],
      by linarith only [hc.2,(abs_lt.mp hu).2]⟩
  have hm : |c| ≤ 2*Real.exp (2*N) :=
    abs_le.mpr ⟨(abs_le.mp hx.mass).1.trans hc.1,hc.2.trans (abs_le.mp hz.mass).2⟩
  exact ⟨⟨hx.strength,hm,hx.matrix⟩,hb,hx.clock,hx.small⟩

theorem ordered_mass (hd : g.Ridge J R A) (ha : 5*R ≤ A)
    (hr : g.Responds norms J R) (hn : (2*Real.pi)^2 ≤ N) (hu : 2*R*(2*Real.pi)^2 ≤ N)
    (hx : Trajectory.Body.Safe β J N x) (hz : Trajectory.Body.Safe β J N z)
    (he : x.2 = z.2) (ho : x.1 ≤ z.1)
    (h₁ : |g.stopped R A x| < R) (h₂ : |g.stopped R A z| < R) :
    |z.1-x.1| ≤ 2*R/(MassRay.price β N/8) ∧
      ∀ c ∈ Icc x.1 z.1, ∀ y, Through (g.sample (c,x.2)) P y R := by
  let f := fun t : ℝ × ℝ => (t.2,x.2)
  have hc : ContinuousOn f (Rect x.1 z.1) :=
    (continuous_snd.prodMk continuous_const).continuousOn
  have hs : ∀ a ∈ Rect x.1 z.1, Trajectory.Body.Safe β J N (f a) :=
    fun a h => mass_between hx hz he h.2
  have hm : g.Motion f x.1 z.1 R (MassRay.price β N/8) 0 := by
    refine g.mass_motion norms ho hs (fun _ _ => rfl) hd.positive hn hu le_rfl ?_ ?_
    · intro t _ u _ c _
      change |g.terminalTest f t c - g.terminalTest f t c| ≤ _
      simp
    intro t ht
    apply Filter.Eventually.of_forall
    intro c hi hb h₀
    refine hr (hs (t,x.1) ⟨ht,left_mem_Icc.mpr ho⟩) ?_
    filter_upwards [hd.nearby ha hc hs ht hi hb h₀] with u hu'
    exact ⟨hs (t,u) ⟨ht,Ioo_subset_Icc_self hu'.1⟩,hu'.2⟩
  have hh : f (0,z.1) = z := Prod.ext rfl he
  have h₂' : |g.stopped R A (f (0,z.1))| < R := by rwa [hh]
  have hd' := hd.estimate hc hs hm
  have ht : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  refine ⟨hd'.displacement ht (left_mem_Icc.mpr ho) (right_mem_Icc.mpr ho) h₁ h₂',?_⟩
  intro b hb y i hi t hti _
  have hb' : |g.stopped R A (f (0,b))| < R :=
    hd'.inside ht (left_mem_Icc.mpr ho) (right_mem_Icc.mpr ho) h₁ h₂' hb
  have h₀ := hs (0,b) ⟨ht,hb⟩
  exact ((retained (g.valid h₀) hd.positive hd.gap (hd.radial _ h₀)
    hb'.le).bound i hi t hti).le

theorem mass_distance (hd : g.Ridge J R A) (ha : 5*R ≤ A)
    (hr : g.Responds norms J R) (hn : (2*Real.pi)^2 ≤ N) (hu : 2*R*(2*Real.pi)^2 ≤ N)
    (hx : Trajectory.Body.Safe β J N x) (hz : Trajectory.Body.Safe β J N z)
    (he : x.2 = z.2) (h₁ : |g.stopped R A x| < R) (h₂ : |g.stopped R A z| < R) :
    |z.1-x.1| ≤ 2*R/(MassRay.price β N/8) := by
  rcases le_total x.1 z.1 with h|h
  · exact (ordered_mass hd ha hr hn hu hx hz he h h₁ h₂).1
  rw [abs_sub_comm]
  exact (ordered_mass hd ha hr hn hu hz hx he.symm h h₂ h₁).1

end Gauge
end Critical.Shield.Method.Vary
