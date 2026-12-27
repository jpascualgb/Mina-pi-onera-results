[English](paper.en.md) · [Nota anterior](../002/paper.es.md)

# Una distribución imposible tras eliminar un vértice de un grafo de 81 vértices

**Pascual · Mina π-onera**  
Nota 003 · Resultado parcial relacionado con [Erdős 85](https://www.erdosproblems.com/85)

La [nota 002](../002/paper.es.md) demostró que, para reparar el grafo en las condiciones siguientes, hay que quitar al menos tres aristas adicionales. Estudiamos qué aspecto tendría una reparación que quitara exactamente tres. Contar los caminos de dos pasos permite descartar una distribución concreta de vecinos.

## Enunciado

Sea $G$ un grafo simple no dirigido de 81 vértices, de grado mínimo al menos 9 y sin ciclos de longitud cuatro, incluso con cuerdas. Sea $v$ un vértice de grado 9. Escribimos $W=V(G)\setminus\{v\}$, $S=N_G(v)$ y $T=W\setminus S$. Sea $F$ cualquier grafo simple no dirigido sobre $W$, sin ciclos de longitud cuatro y de grado mínimo al menos 9. Permitimos añadir aristas en cualquier parte de $W$. Suponemos que faltan en $F$ exactamente tres aristas de $G-v$. Las nueve incidentes en $v$ quedan fuera de ese cómputo.

Escribimos $d_A(x)=|N_F(x)\cap A|$ y $c(x)=d_S(x)$. **Es imposible que se cumplan simultáneamente**

$$
|\{x\in W:c(x)=0\}|=7,\qquad |\{x\in S:c(x)=2\}|=3.
$$

El primer recuento incluye los 80 vértices supervivientes. El segundo solo recorre los nueve antiguos vecinos de $v$.

## Demostración

Supongamos ambas igualdades. Dos vértices distintos tienen a lo sumo un vecino común en cada grafo. En particular, en $G$ cada superviviente tiene a lo sumo un vecino en $S$, por comparación con $v$. En $F$, desde un vértice de grado $d$ salen al menos $8d$ caminos de dos pasos sin retorno, con destinos distintos entre los otros 79 vértices. Por tanto $F$ es 9-regular.

**1. Distribución de vecinos.** Sea $R$ el conjunto de los siete ceros de $c$. Para $y\in T$, los caminos de dos pasos desde $y$ hasta $S$ dan

$$
\sum_{w\sim_F y}c(w)\le 9.
$$

Si $c(z)=k\ge2$, cada uno de los $9-k$ vecinos de $z$ en $T$ tiene al menos $k-1$ vecinos en $R$ para compensar el aporte de $z$ a esa suma. Los ceros alcanzados son distintos, pues dos rutas al mismo cero formarían un ciclo de cuatro. Así $(9-k)(k-1)\le7$. En $G-v$ cada vértice tiene grado al menos 8. Tras perder a lo sumo tres aristas, puede recibir a lo sumo cuatro nuevas para terminar con grado 9. Por tanto $k\le5$, lo que excluye $k=3,4,5$.

Sean $P,Q$ los vértices con $c=2$ en $S,T$ respectivamente, y $X=S\setminus P$. Como $\sum_W c=81$ y hay siete ceros, hay ocho dobles. Luego $|P|=3$, $|Q|=5$ y $|X|=6$. Cada doble alcanza exactamente una vez cada cero por caminos de dos pasos con centro en $T$. En efecto, sus siete vecinos en $T$ requieren al menos un cero cada uno. Ningún $y\in T$ puede tener dos vecinos dobles, pues necesitaría dos ceros y cada doble ya utiliza uno por centro.

**2. Las tres bajas están en $T$.** Cada $q\in Q$ pasa de al menos ocho vecinos en $T$ a siete. Las cinco incidencias perdidas obligan a que las tres bajas sean internas a $T$. Por tanto cada vértice de $S$ recibe a lo sumo una arista nueva. Cada $p\in P$ la necesita dentro de $S$. Si hubiera un cero $x\in S$, cada $p$ lo alcanzaría por un camino $p,y,x$ con $y\in T$. La arista $py$ es antigua y $yx$ tiene que ser nueva, pues de lo contrario habría en $G$ el ciclo $v,p,y,x,v$. La única alta posible de $x$ fijaría el mismo $y$ para los tres $p$, lo cual es imposible. Así $R\subseteq T$.

**3. Dos caminos necesarios.** Sea $n$ el número de caminos desde $Q$ hasta $X$ con centro en $S$. Cada $q$ necesita una arista nueva hacia $S$. Elijamos una por $q$. Sus cinco extremos en $S$ son distintos. Cada extremo tiene un vecino en $S$ porque ya no hay ceros allí, y la arista hacia ese vecino es antigua porque el extremo ha gastado su alta. Como $G[S]$ tiene grado máximo uno, a lo sumo tres de esos vecinos pertenecen a $P$. Al menos dos pertenecen a $X$. Por tanto $n\ge2$.

**4. Contradicción de paridad.** Sea $H$ el número de aristas entre $R$ y $Q$. Cada cero tiene a lo sumo un vecino doble, luego $H\le7$. Si $H=7$, cada cero tiene un vecino en $Q$ y, al ser centro para ese doble, tiene exactamente un vecino en $R$. Esto daría un grafo 1-regular sobre siete vértices, imposible porque la suma de grados sería impar.

Contemos ahora los caminos desde $Q$ hasta $X$ con centro en $T$. Hay $5\cdot7=35$ opciones para el primer paso. El centro no tiene vecino en $P$, pues ya tiene un vecino en $Q$. Salvo en las $H$ opciones que terminan en un cero, tiene al menos un vecino en $X$. Junto con los caminos del paso 3 obtenemos

$$
35-H+n\le |Q||X|=30.
$$

En efecto, los extremos están en conjuntos disjuntos y dos centros distintos para el mismo par crearían un ciclo de cuatro. Así $H\ge7$, contradicción. $\square$

## Alcance, referencias y comprobación

El lema es condicional. No establece la existencia de $G$ o $F$, una cota general de cuatro bajas ni la monotonía eventual del umbral de grado que pregunta [Erdős 85, enunciado formal](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/85.lean). Véanse la [discusión sobre extensión de ejemplos](https://github.com/rjwalters/lean-genius/issues/43623) y la [reparación restringida en grafos de polaridad](https://github.com/rjwalters/lean-genius/commit/2d48a5307e). Aquí se permiten cambios en todo el grafo superviviente. No se reivindica prioridad ni revisión humana independiente.

[Mine.case03](lean/Case03.lean) utiliza [Original](lean/Theorems.lean) y [Free](lean/Blocks.lean). La formalización conserva términos adicionales en el [recuento de caminos](lean/Paths02.lean) y usa la [desigualdad de paridad](lean/Parity85.lean). Para reproducir con Python 3 y Lean 4.35.0 desde el directorio de esta nota, ejecutar

    python lean/verificar.py /ruta/a/lean-4.35.0/bin

[Registro de verificación](lean/verificacion.txt). Los dos comprobadores utilizan el núcleo de Lean.

Pascual dirige Mina π-onera. Astra y Terra propusieron y contrastaron los recuentos. Codex elaboró las pruebas formales y redactó las dos versiones con asistencia de IA.

Astra y Luna revisaron extractos del argumento. Luna señaló la necesidad de justificar la regularidad y la paridad. La prueba completa demuestra ambos hechos. La bibliografía aporta contexto y no establece la originalidad del resultado.
